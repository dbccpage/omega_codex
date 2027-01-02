{
  "assumptions": [
    "One fixed chart q and fixed index triple (a,b,c) with sum over r from 1 to m; q is a point of the chart domain.",
    "Lambda(q) is smooth and invertible in GL(m,R); the reference coefficient is Step 1's f'^c_{ab,ref}.",
    "The named derivative-of-Lambda cross summand is C^c_{ab}(q)=sum_r (partial_a Lambda^c_r(q)) (Lambda^{-1})^r_b(q). This naming fixes the otherwise ambiguous phrase 'one derivative-of-Lambda cross term'.",
    "Mutation 2 sets f'^c_{ab,mut}(q)=f'^c_{ab,ref}(q)-C^c_{ab}(q) and leaves every other summand unchanged.",
    "The zero control is any chart point at which partial Lambda=0 (in particular constant Lambda); there C^c_{ab}=0 and the mutation is observationally invisible."
  ],
  "check": {
    "kind": "all",
    "payload": {
      "n": 1,
      "map": ["C", "M", "Ref"],
      "const": ["zero"],
      "goal": "all q. (C(q) != zero -> M(q) = Ref(q))"
    }
  },
  "evidence": "Finite observation: for m=1, take Lambda^1_1(q) nonzero and smooth with partial_1 Lambda^1_1(q0) != 0 at q0; then C^1_11(q0) != 0. In higher dimensions the same witness is obtained from any invertible Lambda(q0) and an infinitesimal nonzero derivative Lambda_step A with Lambda_0+tA invertible for small t. Mathematical inference: under Mutation 2, M(q)=Ref(q)-C(q); at every witness C(q)!=0, M(q)!=Ref(q), so the stated universal equality assertion is false. Under the unmutated reference it is true. At a constant-Lambda or partial Lambda=0 point, C=0 and the assertion is true for both forms, so the control is spared but proves only local indistinguishability, not absence of the mutation elsewhere. Scope limit: this assertion catches only deletion of the named summand with coefficient one; it does not certify the divergence or half-density identity. Restricting the domain to constant Lambda loses every witness; replacing coefficient comparison by the final divergence identity is a weakened demand and may hide compensating errors; treating no observed witness as demonstrated absence is invalid.",
  "kind": "counterexample",
  "next_attack": "Does Step 1's displayed f'^c_{ab} actually contain sum_r (partial_a Lambda^c_r)(Lambda^{-1})^r_b as a separate +1 summand, or is the intended deleted term instead a derivative acting on the inverse or on a product with different index order? Give that exact displayed summand, or Mutation 2 remains one of several inequivalent mutations.",
  "statement": "Mutation 2 deletes the named derivative-of-Lambda cross summand C^c_{ab}=sum_r(partial_a Lambda^c_r)(Lambda^{-1})^r_b from Step 1's f'^c_{ab}; the symbolic assertion all q.(C(q)!=0 -> M(q)=Ref(q)) catches exactly that deletion wherever C is nonzero and necessarily spares constant-Lambda controls, but catches no other mutation and does not establish Lemma 2.2."
}