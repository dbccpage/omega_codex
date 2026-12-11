# Candidate PO extension (draft, for review — canonical manuscript untouched)

## §E.1 Nonattainment schema
For admissible class A, cost C, C* = inf: criteria Pₙ(f) := A(f) ∧
C(f) ≤ C* + 1/(n+1). Approximation (∀n Attainable Pₙ) plus strict
nonattainment (∀f∈A, C(f) > C*) gives ¬Attainable(∧Pₙ) and no least
attainable criterion in {Pₙ}∪{infimum}. Mechanized conditional schema:
CampaignA.lean. Instantiation: three-marginal Coulomb (external Thm 1.1 +
Prop 6.1 supplied). PO finite-dimensional quantities are attained; this
section prices the infinite-dimensional/measure Terms PO currently lacks.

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
D_min(ε) attained (least Nat) when reachable; residual infimum e_D
attainment independent, needs closedness Term. Schmidt tail identity
supplied (Eckart–Young), finite exact controls in controls_cd.py.
