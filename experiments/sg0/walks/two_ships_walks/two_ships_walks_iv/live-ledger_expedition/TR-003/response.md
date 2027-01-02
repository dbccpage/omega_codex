{
  "assumptions": [
    "Single coordinate chart; Lambda(q) is smooth and invertible on it, so det Lambda is nonzero and has fixed sign on each connected piece.",
    "v'_a = sum_b Lambda_a^b v_b as derivations; t_a and t'_a are functions whose transformation law is not supplied by the displayed data.",
    "Ordinary-lift control: t_a = 0 and D_a psi = v_a psi + (1/2) div(v_a) psi.",
    "The half-density factor must be |det Lambda|^{-1/2}; replacing it by (det Lambda)^{-1/2} requires a complex square-root branch when det Lambda < 0.",
    "Comparison domain: same displayed report data (Lambda, v_a, psi) with t/D rule omitted; demanded readout is the displayed divergence-plus-t and half-density identity.",
    "A domain failure such as undefined real (-1)^{-1/2} is distinct from absence of a witnessed residual pair."
  ],
  "check": {
    "kind": "antibody",
    "payload": {
      "trigger": {
        "before": {
          "scenario": "Lambda=[[1,y],[0,1]], v_1=∂x, v_2=∂y, q=(0,0), t=t'=0",
          "lift": "D_a psi = v_a psi + (1/2) div(v_a) psi",
          "det_factor": "|det Lambda|^{-1/2}=1"
        },
        "after": {
          "scenario": "same",
          "lift": "same ordinary lift",
          "det_factor": "same",
          "residual": "D'_1 psi - |det Lambda|^{-1/2} sum_b Lambda_1^b D_b psi = +1/2 psi (reverse subtraction gives -1/2 psi); div(v'_1)+t'_1 - [sum_b Lambda_1^b(div v_b+t_b)+v'_1 ln|det Lambda|] = 1"
        },
        "mapping": {
          "scenario": "scenario",
          "lift": "lift",
          "det_factor": "det_factor",
          "residual": "residual"
        }
      },
      "control": {
        "before": {
          "scenario": "constant Lambda=I_2, v_1=∂x, v_2=∂y, q=(0,0), t=t'=0",
          "lift": "D_a psi = v_a psi + (1/2) div(v_a) psi",
          "det_factor": "|det Lambda|^{-1/2}=1"
        },
        "after": {
          "scenario": "same",
          "lift": "same ordinary lift",
          "det_factor": "same",
          "residual": "D'_1 psi - |det Lambda|^{-1/2} sum_b Lambda_1^b D_b psi = 0; divergence-plus-t discrepancy = 0"
        },
        "mapping": {
          "scenario": "scenario",
          "lift": "lift",
          "det_factor": "det_factor",
          "residual": "residual"
        }
      }
    }
  },
  "evidence": "Mathematical inference (Jacobi part): where Lambda is smooth and invertible, det Lambda is nonzero and locally of constant sign, so ln|det Lambda| is smooth and d ln|det Lambda| = tr(Lambda^{-1} dLambda) = sum_{b,c}(Lambda^{-1})_c^b dLambda_b^c. Applying v'_a gives v'_a(ln|det Lambda|)=sum_{b,c}(Lambda^{-1})_c^b v'_a(Lambda_b^c), even when det Lambda<0, because the absolute value removes the sign. Finite observation (obstruction for the rest of Lemma 2.2): in one two-dimensional chart take Lambda=[[1,y],[0,1]], v_1=∂x, v_2=∂y, so v'_1=∂x+y∂y and div(v'_1)=1 at (0,0), while div(v_1)=div(v_2)=0, det Lambda=1, and v'_1 ln|det Lambda|=0. Also sum_b v_b(Lambda_1^b)=v_2(y)=1, not 0. With the ordinary lift and t=t'=0, at (0,0) the divergence-plus-t discrepancy is 1, and the half-density residual is +1/2 psi under one subtraction order (equivalently -1/2 psi under the reverse order). Thus the displayed report p does not determine the demanded readout d: ordinary lift and the compensated hidden rule t'_1=-1 share the displayed (Lambda,v_a,psi) data but give residuals +1/2 and 0. This is a witnessed obstruction, not mere unavailability of a witness; adding the compensating t-rule is a report refinement that repairs the identity but changes/loses the witness to the original ordinary-lift demand, and taking arbitrary t' makes the statement tautological. Sign replacement is a separate domain failure: for the constant transposition T=[[0,1],[1,0]], det T=-1, |det T|^{-1/2}=1 is a real positive half-density factor, whereas (det T)^{-1/2}=(-1)^{-1/2}=±i is nonreal and ln(det T) has no real smooth value, so the real logarithmic/derivative identity is undefined. A formal complex branch also introduces a sign cocycle: i^2=-1 while det(T^2)=+1. This domain failure cannot cure the det=+1 obstruction at (0,0), and deleting det<0 cases only removes the sign symptom while leaving the hidden t/D rule. Proposed action: state the transformation law for t'_a and the definition of D_a as explicit hypotheses, rerun the exact (0,0) control, or restrict the claim; do not count a compensated t-rule as proof of the ordinary lift or silently switch between |det| and det.",
  "kind": "counterexample",
  "next_attack": "Will you state the t_a-to-t'_a transformation law and the definition of D_a explicitly, then rerun Lambda=[[1,y],[0,1]] at (0,0) with the ordinary lift and t=t'=0, or withdraw the unconditional half-density intertwining identity and confine the det<0 discussion to replacing |det| by det?",
  "statement": "Under the displayed hypotheses without a stated t/D rule, the half-density identity is false for the ordinary lift: Lambda=[[1,y],[0,1]], v_1=∂x, v_2=∂y, psi=1 at q=(0,0) gives a +1/2 psi residual (or -1/2 in reverse subtraction) despite det Lambda=+1, so the lemma holds only after adding an unstated Div+t hypothesis; independently, replacing |det Lambda| by det Lambda fails already at the constant transposition because (-1)^{-1/2} is not a real half-density."
}