{
  "assumptions": [
    "Indices run 1..m and sums are explicit; v'_a = Σ_b Λ_a^b v_b; [X,Y]f = X(Yf) - Y(Xf) is the standard Lie-bracket convention; [v_a,v_b] = Σ_c f_ab^c v_c; t_a = Σ_c f_ac^c.",
    "The setting is one coordinate chart q, Λ(q) is smooth and invertible, div is chart divergence of a vector field, and f = |det Λ|^{-1/2} is defined because det Λ is nonzero.",
    "Comparison domain: pairs consisting of displayed data (v_a, Λ, ψ, point) and an operator reading D. Report p retains the displayed data; demand d assigns whether the displayed half-density identity holds.",
    "Two candidate readings are distinguished: the ordinary chart half-density lift D_aψ = v_aψ + 1/2 div(v_a)ψ, and the t-augmented lift D_aψ = v_aψ + 1/2(div v_a + t_a)ψ."
  ],
  "check": {
    "kind": "antibody",
    "payload": {
      "trigger": {
        "before": {
          "D": "D",
          "P": "(0,0); v1=partial_x; v2=e^x partial_y; Lambda=diag(1,e^x); psi=1"
        },
        "after": {
          "D_prime": "ordinary lift: identity false (-1/2 != 0)",
          "P_prime": "(0,0)"
        },
        "mapping": {
          "D": "D_prime",
          "P": "P_prime"
        }
      },
      "control": {
        "before": {
          "D": "D",
          "P": "(0,0); v1=partial_x; v2=e^x partial_y; Lambda=diag(1,e^x); psi=1"
        },
        "after": {
          "D_prime": "t-augmented lift: identity true (1/2 = 1/2)",
          "P_prime": "(0,0)"
        },
        "mapping": {
          "D": "D_prime",
          "P": "P_prime"
        }
      }
    }
  },
  "evidence": "FINITE OBSERVATION/WITNESS: In the one chart q=(x,y), set v_1=∂_x, v_2=e^x∂_y and Λ=diag(1,e^x), so |det Λ|=e^x>0. At (0,0) with ψ=1, div v_1=div v_2=0 and [v_1,v_2]=v_2, hence f_12^2=1, t_1=1 and t_2=0. Take two readings x and y with the same displayed report p, namely the same v_a, Λ, ψ, point and t: in x, D_aψ=v_aψ+(1/2)div(v_a)ψ; in y, D_aψ=v_aψ+(1/2)(div v_a+t_a)ψ. Thus p(x)=p(y). For the demand d='the half-density identity holds at (0,0)', d(x)≠d(y): under x, v'_1=v_1 and div v'_1=0, while f=e^{-x/2}, so the left side D'_1(fψ)|_0 = -1/2 and the right side f Σ_b Λ_1^b D_bψ|_0 = 1*(1*0+0*0)=0; the ordinary reading therefore gives -1/2≠0. Under y, t'_1=2, so the left side is -1/2+(1/2)*2=1/2 and the right side is (1)*(1*(1/2*1))=1/2. This is a witnessed obstruction pair (x,y), not mere unavailability of a witness.\n\nMATHEMATICAL INFERENCE: Direct expansion gives f'_ab^c = Σ_{g,d,e}(Λ^{-1})_g^c Λ_a^d Λ_b^e f_de^g + Σ_{g,d}(Λ^{-1})_g^c Λ_a^d v_d(Λ_b^g) - Σ_{g,e}(Λ^{-1})_g^c Λ_b^e v_e(Λ_a^g). Contracting gives t'_a = Σ_c f'_ac^c = Σ_d Λ_a^d t_d + v'_a(ln|det Λ|) - Σ_b v_b(Λ_a^b). Since div v'_a = Σ_b Λ_a^b div v_b + Σ_b v_b(Λ_a^b), adding yields div v'_a + t'_a = Σ_b Λ_a^b(div v_b+t_b) + v'_a(ln|det Λ|). If and only if D is defined with the hidden term t_a/2, the half-density identity then follows algebraically by absorbing v'_a(f)/f=-(1/2)v'_a(ln|det Λ|). This inference does not prove the identity for the ordinary lift.\n\nPROPOSED ACTION AND LOST WITNESS: State D_a explicitly. If D_a=v_a+(1/2)div v_a is intended, the displayed identity is false at the witness above and must be repaired or withdrawn; if D_a=v_a+(1/2)(div v_a+t_a) is intended, that extra t_a/2 is a changed demand and a hidden rule, not a consequence of the displayed data. The t-augmentation is simultaneously a build and a repair of the report, so it cannot be counted as two primitive rules for the original task. Mutating D makes the finite witness vanish, but vanishing by changing the operator is not demonstrated absence of obstruction in the original report; removing the point, changing the demand, or weakening acceptance to 'there exists some D' would likewise hide the same failure.",
  "kind": "counterexample",
  "next_attack": "Will you state D_aψ=v_aψ+(1/2)(div v_a+t_a)ψ as an explicit hypothesis and rerun the (0,0) control, or withdraw the half-density identity under the ordinary chart half-density lift?",
  "statement": "As stated, the half-density identity is not determined by the displayed data: the ordinary lift D_aψ=v_aψ+(1/2)div(v_a)ψ has the finite counterexample (-1/2≠0) at (0,0), and the identity holds only after the hidden mutation D_aψ=v_aψ+(1/2)(div v_a+t_a)ψ is imposed."
}