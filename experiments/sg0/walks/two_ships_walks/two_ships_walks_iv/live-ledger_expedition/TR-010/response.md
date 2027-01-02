{
  "assumptions": [
    "comparison domain: smooth invertible Λ(q) in GL(m,R) on one chart; m≥2 only for the non-integrability mutation",
    "fixed report p and demand d as stated",
    "witnessed obstruction is a pair x,y with p(x)=p(y) and d(x)≠d(y)",
    "report refinement can both build and repair",
    "removing a case, changing the demand, and weakening acceptance terms are tracked separately",
    "unavailability of a witness is distinct from demonstrated absence of obstruction",
    "literal checking reading: D_a is coordinate differentiation and div is the stated coordinate divergence; any connection is a hidden rule"
  ],
  "check": {
    "kind": "rewrite",
    "payload": {
      "before": {
        "control_L": "D'_a(|det Λ|^{-1/2}ψ) with Λ=diag(2,1), D=∂",
        "control_R": "|det Λ|^{-1/2}Σ_b Λ_a^b D_bψ with Λ=diag(2,1)",
        "mutation_L": "D'_a(|det Λ|^{-1/2}ψ) with Λ=diag(e^{-q1},1), D=∂",
        "mutation_R": "|det Λ|^{-1/2}Σ_b Λ_a^b D_bψ with Λ=diag(e^{-q1},1)",
        "nonintegrable_frame": "Λ(q)=[[1,q1],[0,1]]"
      },
      "after": {
        "control_L_nf": "|det Λ|^{-1/2}Σ_b Λ_a^b ∂_bψ",
        "control_R_nf": "|det Λ|^{-1/2}Σ_b Λ_a^b ∂_bψ",
        "mutation_L_nf": "|det Λ|^{-1/2}Σ_b Λ_a^b∂_bψ − (1/2)|det Λ|^{-1/2}ψ Σ_b Λ_a^b∂_b ln|det Λ|",
        "mutation_R_nf": "|det Λ|^{-1/2}Σ_b Λ_a^b∂_bψ",
        "nonintegrable_frame_nf": "∂_q1 Λ^1_2=1 ≠ ∂_q2 Λ^1_1=0; not a one-chart coordinate Jacobian, so ∂'_a is not supplied"
      },
      "mapping": {
        "control_L": "control_L_nf",
        "control_R": "control_R_nf",
        "mutation_L": "mutation_L_nf",
        "mutation_R": "mutation_R_nf",
        "nonintegrable_frame": "nonintegrable_frame_nf"
      }
    }
  },
  "evidence": "Finite observation: the constant-determinant control Λ=diag(2,1) passes because the extra log-determinant derivative vanishes; a finite rewrite there cannot establish the universal claim. Mathematical inference: take the genuine chart q'^1=e^{q1}, q'^2=q2, so Λ_a^b=∂q^b/∂q'^a has det Λ=e^{-q1} and D'_a=Λ_a^b∂_b. With ψ=1, D'_1(|det Λ|^{-1/2}ψ)=∂_{q'^1}(q'^1)^{1/2}=1/(2√q'^1)≠0, while |det Λ|^{-1/2}Σ_b Λ_1^b∂_bψ=0. Symbolically the omitted term is −(1/2)|det Λ|^{-1/2}ψ Σ_b Λ_a^b∂_b ln|det Λ|. Hence the varying-det chart and constant-det control form a witnessed obstruction pair whenever demand d is the literal identity. If D is instead a density-covariant connection, its definition and connection term are missing; adding them is a hidden rule and can turn the identity into a definition or changed demand, not a proof of the literal formula. Independently, Λ=[[1,q1],[0,1]] is smooth and invertible but violates the coordinate-Jacobian symmetry ∂_q1Λ^1_2=∂_q2Λ^1_1, so no one-chart primed derivative exists without an added connection or integrability hypothesis; that is merely an unavailable witness, not demonstrated absence of obstruction. Finally, div(v'_a)+t'_a has an a-indexed covector right side while ordinary divergence is scalar, and the Λ orientation needed by the two identities is never fixed. Proposed action: restrict to constant determinant/integrable Jacobians or add a specified connection; both remove cases or change acceptance and therefore do not establish the original demand.",
  "kind": "counterexample",
  "next_attack": "What exact local definition and GL-transform law do D_a, D'_a, and div have, and which term cancels −(1/2)|det Λ|^{-1/2}ψ Σ_b Λ_a^b∂_b ln|det Λ| and the curvature obstruction for the non-Jacobian field Λ(q)=[[1,q1],[0,1]]?",
  "statement": "Under the stated GL(m,R) and one-chart hypotheses alone, Lemma 2.2 is not established: on the literal derivative/divergence reading the half-density identity already fails for a genuine varying-determinant chart, and arbitrary smooth Λ include non-Jacobian fields, so an unstated density connection or integrability clause is hidden."
}