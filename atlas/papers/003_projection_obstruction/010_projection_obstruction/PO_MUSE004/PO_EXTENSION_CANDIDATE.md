# Candidate PO extension (draft, for review — canonical manuscript untouched)

## §E.1 Nonattainment schema
For admissible class A, cost C, C* = inf: criteria Pₙ(f) := A(f) ∧
C(f) ≤ C* + 1/(n+1). Approximation (∀n Attainable Pₙ) plus strict
nonattainment (∀f∈A, C(f) > C*) gives ¬Attainable(∧Pₙ) and no least
attainable criterion in {Pₙ}∪{infimum}. Mechanized conditional schema:
CampaignA.lean. Instantiation: three-marginal Coulomb (external Thm 1.1 +
Prop 6.1 supplied). In PO, the finite-dimensional quotient distance is
attained because the coboundaries form a closed subspace, and the
nearest-product distance is attained by compactness of the product-state set.

## §E.2 Augmented observability constant
h_{k,ℓ} := inf_{ω∉B^k} (‖dω‖+‖ℓω‖)/dist(ω,B^k). h>0 ⟺ uniform quotient
observability (Thm 7.9 form), scaling equivalence mechanized
(CampaignB.lean). Uniformity across a family is the content; per-complex
positivity is kernel condition + compactness Term. Coefficient field and
normalization are Terms: RP² h_Q=2, h_F2=0; normalized Hamming costs N on
direct sums. Report dimension must grow with dim H¹.

## §E.3 Descent under transformation families
M hyperinvariant ⟺ ∀A∈C(T) Factors(p_M, p_M∘A) under section/subtraction/
kernel-normalisation/cancellation Terms; bare form false (counterexample
in REPORT_CD.md). ¬hyperinvariant yields witnessed obstruction pair.

## §E.4 Capacity attainment split
The least Nat D with e_D ≤ ε exists when that set is nonempty. At
e_D = ε a feasible approximant requires attainment of e_D. The least D
with an actual approximant within ε also exists whenever such a D exists,
by the same least-Nat theorem. Schmidt tail optimality is supplied by
Eckart–Young. Exact finite truncation controls are in controls_cd.py.
