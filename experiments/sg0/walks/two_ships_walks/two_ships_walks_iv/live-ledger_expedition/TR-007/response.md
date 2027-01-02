{
  "assumptions": [
    "Mutation 1 changes only the checker expression |det Lambda|^{-1/2} to (det Lambda)^{-1/2}; it does not alter t_a, D_a, psi, or the Lamdba transformation law.",
    "The comparison domain includes Lambda in GL(2,R) with det Lambda < 0 and, separately, with det Lambda > 0.",
    "Witness: Lambda_minus = diag(-1,1), det=-1, reference |det Lambda|^{-1/2}=1; control: Lambda_plus = diag(4,1), det=4, reference factor=1/2.",
    "No real principal branch of (det Lambda)^{-1/2} exists at det Lambda < 0; for any complex branch, its square is 1/det Lambda < 0, whereas the reference square is 1/|det Lambda| > 0.",
    "If the checker restricts Lambda to GL^+(2,R), the mutation is algebraically equivalent to the original expression and the det Lambda < 0 catch is vacuous.",
    "This is a checker-regression assertion only; it neither establishes Lemma 2.2 nor supplies the previously missing t'_a/D_a rule or quotient-manifold step."
  ],
  "check": {
    "kind": "antibody",
    "payload": {
      "trigger": {
        "before": {
          "expr_original": "|det Lambda|^{-1/2}",
          "case_neg": "Lambda_minus=diag(-1,1), det=-1, reference=1",
          "case_pos": "Lambda_plus=diag(4,1), det=4, reference=1/2"
        },
        "after": {
          "expr_after_mutation": "(det Lambda)^{-1/2}",
          "neg_result": "REJECT: det=-1; mutated factor is undefined/nonreal (principal complex -i), not equal to reference 1. Assertion: det(Lambda)<0 => (det Lambda)^{-1/2} != |det Lambda|^{-1/2}; branch-independent test: ((det Lambda)^{-1/2})^2 = (det Lambda)^{-1} < 0, while (|det Lambda|^{-1/2})^2 = |det Lambda|^{-1} > 0.",
          "pos_result": "CONTROL: det=4; mutated 4^{-1/2}=1/2 equals reference; accept."
        },
        "mapping": {
          "expr_original": "expr_after_mutation",
          "case_neg": "neg_result",
          "case_pos": "pos_result"
        }
      },
      "control": {
        "before": {
          "expr_original": "|det Lambda|^{-1/2}",
          "case_neg": "Lambda_minus=diag(-1,1), det=-1, reference=1",
          "case_pos": "Lambda_plus=diag(4,1), det=4, reference=1/2"
        },
        "after": {
          "expr_after_mutation": "(det Lambda)^{-1/2}",
          "neg_result": "MUST STILL BE CAUGHT BY TRIGGER: det=-1; mutated factor not equal to reference 1.",
          "pos_result": "ACCEPT: det=4; 4^{-1/2}=1/2=|4|^{-1/2}; positive-determinant case must be spared."
        },
        "mapping": {
          "expr_original": "expr_after_mutation",
          "case_neg": "neg_result",
          "case_pos": "pos_result"
        }
      }
    }
  },
  "evidence": "Finite observation: at Lambda_minus=diag(-1,1), det=-1, the original factor is |det|^{-1/2}=1; the mutated factor (det)^{-1/2} is not real under the principal real interpretation and its square is -1, so it cannot equal 1. At the positive control Lambda_plus=diag(4,1), det=4, both factors are 1/2. Mathematical inference: for every det Lambda<0, the mutated factor either is not real or, for any complex branch r with r^2=(det Lambda)^{-1}, has r^2<0 while the reference square is >0; hence the equality demanded by the checker is impossible, independently of branch choice. With report p='checker admits as in-domain' and demand d='mutated factor equals |det Lambda|^{-1/2}', the pair x=Lambda_minus, y=Lambda_plus has p(x)=p(y)=admitted but d(x)=false and d(y)=true, so it is a witnessed obstruction if the checker admits both. Proposed action: make the antibody reject the negative-det trigger and accept the positive-det control; do not remove det<0 from the comparison domain or redefine the demand over complex values, because that makes the failure vanish without repairing the sign/absolute-value mutation. Unavailability of diag(-1,1) in a GL^+ checker is not demonstrated absence of obstruction. Passing this mutation check leaves the earlier Step 3/5/6 deficiencies untouched: no stated t'_a/D_a law, no witnessed nonintegrability resolution, and no validation of Lemma 2.2 for arbitrary smooth invertible Lambda.",
  "kind": "counterexample",
  "next_attack": "Does the checker's exact domain and square-root branch include Lambda=diag(-1,1) and require rejection there, or does it restrict to GL^+, in which case Mutation 1 is indistinguishable from the original and the catch assertion is vacuous?",
  "statement": "Mutation 1 is the checker substitution |det Lambda|^{-1/2} -> (det Lambda)^{-1/2}; it is caught exactly only by an assertion admitting det Lambda<0 and requiring rejection at Lambda_minus=diag(-1,1), where the mutated factor is unequal to the reference factor 1 (branch-independent squared test: (det Lambda)^{-1}=-1 vs |det Lambda|^{-1}=1), while the det>0 control Lambda_plus=diag(4,1) yields 1/2 in both forms and must be accepted."
}