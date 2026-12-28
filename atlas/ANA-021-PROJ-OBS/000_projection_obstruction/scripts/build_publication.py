"""Render both publication manuscripts and the exact ring figure.

Requires Pandoc 3.7.0.2, Tectonic 0.17.0 (prepared cache), and reportlab.
Rendering proves no mathematics. ZIP reproducibility is a separate check.
Run from any directory: python scripts/build_publication.py
"""
from __future__ import annotations

import csv
import math
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

import build_paper_artifacts as main

ROOT = main.PACKAGE_ROOT
PRA = ROOT / "docs" / "physical_review_a"


def ring_gap(length: int, theta: float) -> float:
    if type(length) is not int or length < 4 or length % 2:
        raise ValueError("a simple alternating ring has even length at least four")
    return (-1) ** (length // 2) * 2 ** (1 - length) * math.sin(4 * theta) ** length


def figure() -> None:
    from reportlab.pdfgen import canvas
    from reportlab.lib.colors import HexColor, black, white
    c = canvas.Canvas(str(PRA / "cycle_comparison.pdf"), pagesize=(540, 330), invariant=1)
    c.setTitle("Exact signed purity gaps on alternating Ising rings")
    c.setAuthor("Jeremy H. Carroll")
    blue, red = HexColor("#165c91"), HexColor("#a92d39")
    for n, cx in ((4, 125), (6, 375)):
        points = [(cx + 40 * math.cos(2*math.pi*k/n+math.pi/4),
                   258 + 40 * math.sin(2*math.pi*k/n+math.pi/4)) for k in range(n)]
        c.setFont("Helvetica-Bold", 11)
        c.drawCentredString(cx, 315, f"{n}-spin ring: order {n}")
        for k, (x, y) in enumerate(points):
            c.setStrokeColor(black); c.setLineWidth(1.5)
            c.setDash(4, 3) if k == 0 else c.setDash()
            c.line(x, y, *points[(k+1) % n])
        c.setDash()
        for k, (x, y) in enumerate(points):
            c.setFillColor(blue if k % 2 == 0 else red)
            c.circle(x, y, 8, stroke=0, fill=1)
            c.setFillColor(white); c.setFont("Helvetica-Bold", 9)
            c.drawCentredString(x, y-3, "A" if k % 2 == 0 else "B")
        c.setFillColor(black); c.setFont("Helvetica", 9)
        c.drawCentredString(cx, 199, "Dashed bond: negate to change the loop sign")
    x0, y0, width, height = 60, 42, 430, 122
    def point(t, g):
        return x0 + width*t/(math.pi/4), y0 + height*(g+0.04)/0.18
    c.setStrokeColor(HexColor("#aaaaaa")); c.setLineWidth(0.5)
    c.setFont("Helvetica", 9)
    for value, label in ((-1/32, "-1/32"), (0, "0"), (1/8, "1/8")):
        yy=point(0,value)[1]
        c.line(x0,yy,x0+width,yy); c.drawRightString(x0-8,yy-3,label)
    for t, label in ((0,"0"), (math.pi/8,"pi/8"), (math.pi/4,"pi/4")):
        xx=point(t,0)[0]; c.drawCentredString(xx,26,label)
    c.drawCentredString(x0+width/2,10,"theta = J t / hbar")
    c.setFont("Helvetica-Bold",10); c.drawString(x0,178,"Signed purity difference P(+) - P(-)")
    rows=[]
    for n, color in ((4,blue),(6,red)):
        path=c.beginPath()
        for k in range(401):
            t=math.pi*k/1600; g=ring_gap(n,t)
            (path.moveTo if k==0 else path.lineTo)(*point(t,g))
            rows.append((n,format(t,'.17g'),format(g,'.17g')))
        c.setStrokeColor(color); c.setLineWidth(2); c.drawPath(path)
        c.setFillColor(color); c.drawString(400,148 if n==4 else 65,f"C{n}")
    c.save()
    with (PRA/'cycle_comparison.csv').open('w',encoding='utf8',newline='') as f:
        writer=csv.writer(f,lineterminator='\n'); writer.writerow(('ring_size','theta','purity_gap')); writer.writerows(rows)


def companion_tex() -> None:
    raw=(PRA/'manuscript.md').read_text(encoding='utf8')
    title=raw.splitlines()[0].removeprefix('# ')
    body=raw.split('## Abstract\n',1)[1]
    abstract, body=body.split('## I. ',1)
    metadata=(f"---\ntitle: '{title}'\nauthor: 'Jeremy H. Carroll'\n"
              f"date: 'Release {main.IDENTITY['release_version']} -- {main.IDENTITY['release_date']}'\n"
              "documentclass: article\nfontsize: 11pt\ncolorlinks: true\nabstract: |\n"
              + ''.join('  '+ln+'\n' for ln in abstract.strip().splitlines())+'---\n\n')
    with tempfile.TemporaryDirectory() as td:
        tmp=Path(td)
        header=main.PREAMBLE.read_text(encoding='utf8').replace('Projection Obstruction for Factorized States','Bond-sign information in Ising cuts')
        (tmp/'header.tex').write_text('\\newcommand{\\POReleaseVersion}{'+main.IDENTITY['release_version']+'}\n'+header,encoding='utf8')
        (tmp/'source.md').write_text(metadata+'## I. '+body,encoding='utf8')
        subprocess.run([main.need('pandoc'),str(tmp/'source.md'),'--standalone','--from','markdown+tex_math_dollars+pipe_tables+raw_tex',
                        '--to','latex','--include-in-header',str(tmp/'header.tex'),'--wrap','preserve','-o',str(PRA/'manuscript.tex')],check=True)
    dest=PRA/'manuscript.tex'
    dest.write_bytes(dest.read_bytes().replace(b'\r\n',b'\n'))


def compile_pdf(tex: Path) -> None:
    env=dict(os.environ,SOURCE_DATE_EPOCH=str(main.SOURCE_EPOCH),FORCE_SOURCE_DATE='1')
    with tempfile.TemporaryDirectory() as td:
        tmp=Path(td)
        shutil.copyfile(tex,tmp/tex.name)
        if tex.parent==PRA: shutil.copyfile(PRA/'cycle_comparison.pdf',tmp/'cycle_comparison.pdf')
        subprocess.run([main.need('tectonic'),'--untrusted','--only-cached','--keep-logs',tex.name],cwd=tmp,env=env,check=True)
        main.audit_log((tmp/tex.with_suffix('.log').name).read_text(encoding='utf8',errors='replace'))
        shutil.copyfile(tmp/tex.with_suffix('.pdf').name,tex.with_suffix('.pdf'))


if __name__=='__main__':
    figure()
    main.build_tex(main.TEX_OUT)
    companion_tex()
    for tex in (main.TEX_OUT,PRA/'manuscript.tex'): compile_pdf(tex)
