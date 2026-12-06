<!-- markdownlint-disable MD013 -->

# Indefinite metric, quotient versus horizontal section

AuthorityEffect: None.

## Statement

In the plane with bilinear form \(\mathrm{diag}(1,-1)\), the line spanned by \((1,1)\) meets its orthogonal complement in itself, so that line and its orthogonal complement do not split the plane. The line spanned by \((1,0)\) meets its orthogonal complement only at the origin, and together they span the plane.

## Terms

The terms are this bilinear form and these two lines. A supermetric, a space of 3-geometries, and a choice of horizontal section are not terms of the statement above.

## Receipt

The two intersections are the solutions of \(x-y=0\) on \(\mathrm{span}\{(1,1)\}\) and of \(x=0\) on the complement of \(\mathrm{span}\{(1,0)\}\). No script was run. Paper 090's Regge section is a different calculation, and its cosine-law row is marked as requiring correction.

## Boundary

The source treats an indefinite supermetric as a reason a quotient of 3-geometries need not supply a horizontal section. That reading needs the geometric setting and the functional analysis that the source's missing Regge script was supposed to witness. `code/regge_gauge_quotient.py` is not on origin/main in the source folder. The superspace claim is not a theorem of paper 090 and not a theorem of this note.

## Countermodel

The line \(\mathrm{span}\{(1,1)\}\) is the finite control: an indefinite form can make a line equal its orthogonal complement. The line \(\mathrm{span}\{(1,0)\}\) is the control that does split. Neither line is a 3-geometry.
