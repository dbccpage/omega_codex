# 06 · What the model supplies

<!-- markdownlint-configure-file { "MD013": false } -->

Put a dot at $(q,p)=(1,0)$ on squared paper. Both trials use the same axes and the same Hamiltonian rule for converting derivatives to motion. In the first trial use the free particle. In the second use a spring. Predict which trial leaves the dot at rest. Then build a separate picture of a shared edge with four tetrahedra around it. What does a fifth identical tetrahedron change?

**Statement.** The same canonical phase space can carry different instantaneous motions. The same lengths on a single regular tetrahedron can occur in edge neighborhoods with different angle deficits.

**Holds on.** In the first comparison the phase space is $\mathbb R^2$ with canonical form $dq\wedge dp$ and the convention $\iota_{X_H}(dq\wedge dp)=dH$. In the second, glue $m$ unit regular tetrahedra cyclically along faces containing the common edge. Use the Euclidean metric on each tetrahedron and the deficit $2\pi$ minus the sum of interior dihedral angles around the edge.

**Extends.** [Chapter 05](05_what_survives_a_loop.md) shows what a sign loop supplies. Here the added terms are a Hamiltonian, or metric sectors and incidences, with explicit rules for reading each. [Hamilton and Noether worksheet](../../hamilton_noether_sources/math_sheet_v5.md) · [Regge model and return checks](../../../atlas/archive/006_quantum_mechanics_and_gravity/000_general_relativity/REGGE_WALK.md)

**Counterexamples.**

| Same supplied record | Additional term in the two trials | Different answer |
| --- | --- | --- |
| Canonical form and point $(1,0)$ | $H=p^2/2$ or $H=(p^2+q^2)/2$ | Velocity $(0,0)$ or $(0,-1)$ in the $(q,p)$ coordinates. |
| Unit lengths of one regular tetrahedron | Four or five incident tetrahedra | Deficits $2\pi-4\theta$ and $2\pi-5\theta$, where $\theta=\arccos(1/3)$. |

**Proof and receipt.** Contraction of $dq\wedge dp$ with a vector $(a,b)$ gives $a\,dp-b\,dq$. Comparing coefficients with $dH$ yields $(\dot q,\dot p)=(H_p,-H_q)$. Substitution gives the two velocities. The conserved momentum in the free case follows from $H_q=0$ everywhere. In the spring case $H_q=q$, and $\dot p=-1$ at the shared point.

For the edge comparison, take the shared unit edge with endpoints $(\pm 1/2,0,0)$. The other two vertices of a unit regular tetrahedron lie in the perpendicular midplane and their radial vectors $u,v$ have squared lengths $3/4$. Their mutual distance is 1, so $u\cdot v=(3/4+3/4-1)/2=1/4$. The internal angle between the two faces through the edge is the angle between these radial vectors, of cosine $1/3$. For $m=4$ or $5$, introduce $m$ other vertices $w_0,\ldots,w_{m-1}$ and take one tetrahedron with outer pair $(w_k,w_{k+1\pmod m})$ per sector. Their faces containing the edge are identified at the common $w_k$. Each sector contributes $\theta$. The deficits differ by exactly $\theta>0$. These are derivations in the two stated models. [Exact checks of the derivatives at the shared point and of the dihedral cosine](check_slices.py)

To take the curvature comparison into a physical model, the parties would need to supply a family of refinements, a calibrated transverse area $A_h>0$, and an independently specified curvature reading at the location. One precise next obligation for a chosen family is to bound the difference between the normalized deficits $\delta_h/A_h$ and that reading by an error tending to zero. The two finite neighborhoods establish the need for incidence information in this deficit formula. They leave the calibration and convergence argument open.

The full path starts with [who is in scope](00_who_is_in_scope.md). The [catalog](../source_catalog.yaml) records where to find the terms and the unresolved obligations for each step.
