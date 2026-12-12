"""Finalize expired KcsA evidence without opening a numerical budget session.

This command can only read retained numerical results, run the finite table
analysis, fetch held-out scoring structures after sealing predictions, and
write the required incomplete report. It never creates an OpenMM context.
"""

import argparse
from pathlib import Path
import sqlite3
import time
import urllib.request

from omega_engine_woland.infrastructure.ion_filter.common import canonical, digest, read, write, verify_frozen
from omega_engine_woland.infrastructure.ion_filter.report import candidate_rows, analyze_search, assemble_report, plots, replay


def finalize(run):
    if (run / 'report.json').exists():
        return replay(run)
    manifest=verify_frozen(run)
    db=sqlite3.connect(f'file:{(run/"budget.sqlite").as_posix()}?mode=ro',uri=True)
    values=db.execute('SELECT seconds_limit,evaluations_limit,spent_seconds,evaluations,active_since,owner FROM budget').fetchone()
    db.close()
    budget=dict(zip(('seconds_limit','evaluations_limit','spent_seconds','evaluations','active_since','owner'),values))
    if budget['owner'] is not None:
        raise ValueError('NUMERICAL_RUN_STILL_ACTIVE')
    budget['remaining_seconds']=max(0,budget['seconds_limit']-budget['spent_seconds'])
    started=time.perf_counter()
    rows=candidate_rows(run,manifest)
    search_start=time.perf_counter()
    predictions=analyze_search(run,rows)
    search_seconds=time.perf_counter()-search_start
    destination=run/'predictions-before-scoring.json'
    if destination.exists():
        if read(destination)!=predictions:
            raise ValueError('SEALED_PREDICTIONS_CHANGED')
    else:
        write(destination,predictions)
    source=run/'postmortem-source.py'
    if not source.exists():
        source.write_bytes(Path(__file__).read_bytes())
    for name in ('6W0A','6W0B','6W0C','6W0D','6W0E'):
        path=run/'scoring'/f'{name}.cif'
        path.parent.mkdir(exist_ok=True)
        if not path.exists():
            try:
                data=urllib.request.urlopen(f'https://files.rcsb.org/download/{name}.cif',timeout=30).read()
                path.write_bytes(data)
            except Exception as error:
                failure=path.with_suffix('.failure.json')
                if not failure.exists():
                    write(failure,{'failure':str(error)})
    result=assemble_report(run)
    plots(run,result)
    result.update(
        budget=budget,
        elapsed_deadline_overrun_seconds=max(0,budget['spent_seconds']-budget['seconds_limit']),
        physical_acquisition_seconds=sum(row.get('elapsed_seconds',0) for items in rows.values() for row in items if row),
        table_search_seconds=search_seconds,
        finalization_seconds=time.perf_counter()-started,
        finalization_scope='Read-only numerical postmortem after budget closure; zero new backend evaluations. Elapsed-clock overrun is retained, not reset or described as compliance.',
        postmortem_source_sha256=digest(source.read_bytes()),
        new_backend_evaluations_during_finalization=0,
    )
    result['artifacts']={p.relative_to(run).as_posix():digest(p.read_bytes()) for p in sorted(run.rglob('*')) if p.is_file() and p.name not in ('budget.sqlite','budget.sqlite-wal','budget.sqlite-shm')}
    result['receipt_digest']=digest(canonical(result))
    write(run/'report.json',result)
    return {k:result[k] for k in ('status','recorded_candidates','converged_candidates','model_status','physical_prediction_gate_passed','elapsed_deadline_overrun_seconds','receipt_digest')}


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--directory',type=Path,required=True)
    args=parser.parse_args()
    print(canonical(finalize(args.directory.resolve())).decode())


if __name__=='__main__':
    main()
