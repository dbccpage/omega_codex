; Ground model with two reports about a single undirected edge.
; Model identity and the declarations below are supplied by the SMT host.
(set-logic UF)
(declare-sort X 0)
(declare-const a X)
(declare-const b X)
(declare-const h X)
(assert (distinct a b))
(define-fun edge ((x X) (y X)) Bool
  (or (and (= x a) (= y b)) (and (= x b) (= y a))))
(assert (edge a b))
(assert (edge b a))

; Can both readings agree and a third occupant exist?
(push 1)
(assert (distinct a b h))
(check-sat) ; sat
(pop 1)

; Can every occupant meet this edge and a third occupant still exist?
(push 1)
(assert (forall ((x X)) (exists ((y X)) (edge x y))))
(assert (distinct a b h))
(check-sat) ; unsat
(pop 1)

; Is the stronger coverage term itself consistent with the readings?
(assert (forall ((x X)) (exists ((y X)) (edge x y))))
(check-sat) ; sat
