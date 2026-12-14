"""Attach the two individually inspected probes to the generated rfl report."""
import csv
from pathlib import Path
with open('results.tsv') as f: rows=list(csv.DictReader(f,delimiter='\t'))
targets={
('InstitutionalReasoning.Recoverable','ReportFiberDescent.ConstantOnFibers'):('IFF','Probe.quotientIff'),
('Anomalon.Reports.Factors','ReportFiberDescent.ConstantOnFibers'):('SEPARATED','Probe.separated')}
log=Path('bridge.log').read_text()
with open('adjudicated.tsv','w') as f:
    out=csv.writer(f,delimiter='\t',lineterminator='\n')
    out.writerow(['Aleph','Math','evidence','owner'])
    for row in rows:
        x,y=row['Aleph'],row['Math']
        status,owner=row['check'],''
        if status=='RFL':owner='PilotPairs.pair'+row['id']
        if (x,y) in targets:
            status,owner=targets[(x,y)]
            if "'"+owner+"'" not in log or 'sorryAx' in log:raise ValueError(owner)
        out.writerow([x,y,status,owner])
