import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.DworkArgument
noncomputable section
namespace ArtinAllFields.EF.EveryFieldAutomorphy.LocalPath.FixedSmithForm
open Matrix
variable {K R D : Type} [CommRing R] [CommRing D] {n : ℕ}

def fix (α : K → R →+* R) : Subring R := ⨅ k, (α k).eqLocus (.id R)

theorem mem_fix {α : K → R →+* R} {x : R} : x ∈ fix α ↔ ∀ k, α k x = x := Subring.mem_iInf

theorem fix_unit {α : K → R →+* R} {x : fix α} (h : IsUnit x.1) : IsUnit x := by
  obtain ⟨y, hy⟩ := h.exists_right_inv
  refine IsUnit.of_mul_eq_one (⟨y, mem_fix.2 fun k => h.mul_left_cancel ?_⟩ : fix α) (Subtype.ext hy)
  have := congrArg (α k) hy
  rwa [_root_.map_mul, mem_fix.1 x.2, _root_.map_one, ← hy] at this

theorem fix_irr {α : K → R →+* R} {x : fix α} (h : Irreducible x.1) : Irreducible x :=
  ⟨fun u => h.not_isUnit (u.map (fix α).subtype), fun _ _ e => (h.isUnit_or_isUnit (congrArg Subtype.val e)).imp fix_unit fix_unit⟩

theorem fix_nf [IsDomain R] [IsDiscreteValuationRing R] {α : K → R →+* R} {d : fix α} (h : Irreducible d.1) (x : fix α) (hx : x ≠ 0) :
    ∃ (k : ℕ) (u : (fix α)ˣ), x = d ^ k * u := by
  obtain ⟨m, u, e⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (x := x.1) (fun e => hx (Subtype.ext e)) h
  have hu : u.1 ∈ fix α := mem_fix.2 fun k => mul_right_cancel₀ (pow_ne_zero m h.ne_zero) (by
    have := mem_fix.1 x.2 k
    rwa [e, _root_.map_mul, map_pow, mem_fix.1 d.2] at this)
  exact ⟨m, (fix_unit (x := ⟨u.1, hu⟩) u.isUnit).unit, Subtype.ext (e.trans (mul_comm _ _))⟩

def Right (M : Matrix (Fin n) (Fin n) R) (v : Fin n → R) (Q : Matrix (Fin n) (Fin n) R) : Prop :=
  IsUnit Q ∧ ∃ P, IsUnit P ∧ M = P * diagonal v * Q

theorem Right.map {M Q : Matrix (Fin n) (Fin n) R} {v} (h : Right M v Q) (f : R →+* D) {v' : Fin n → D}
    (hv : ∀ l, Associated (v' l) (f (v l))) : Right (M.map f) v' (Q.map f) := by
  obtain ⟨hQ, P, hP, rfl⟩ := h
  choose u hu using hv
  refine ⟨hQ.map f.mapMatrix, P.map f * diagonal fun l => (u l).1,
    (hP.map f.mapMatrix).mul (isUnit_diagonal.2 (Pi.isUnit_iff.2 fun l => (u l).isUnit)), ?_⟩
  rw [Matrix.map_mul, Matrix.map_mul, diagonal_map (map_zero f), Matrix.mul_assoc (P.map f) (diagonal fun l => (u l).1), diagonal_mul_diagonal]
  simp only [← hu, mul_comm]

theorem Right.gl {M Q : Matrix (Fin n) (Fin n) R} {v} (h : Right M v Q) :
    ∃ H H' : GL (Fin n) R, M = H.val * diagonal v * H'.val ∧ H'.val = Q :=
  let ⟨hQ, _, hP, e⟩ := h; ⟨hP.unit, hQ.unit, e, rfl⟩

theorem exists_equivariant {G I Y : Type} [Group G] [MulAction G I] (b : G → Y → Y) (hb : ∀ g h y, b (g * h) y = b g (b h y))
    (P : I → Y → Prop) (hP : ∀ g i y, P i y → P (g • i) (b g y)) (ex : ∀ i, ∃ y, P i y ∧ ∀ g, g • i = i → b g y = y) :
    ∃ f : I → Y, (∀ i, P i (f i)) ∧ ∀ g i, b g (f i) = f (g • i) := by
  choose y hy hs using ex
  obtain ⟨r, r1, r2⟩ : ∃ r : I → I, (∀ (g : G) i, r (g • i) = r i) ∧ ∀ i, ∃ g : G, g • r i = i :=
    ⟨fun i => (Quotient.mk (MulAction.orbitRel G I) i).out, fun g i => congrArg Quotient.out (Quotient.sound ⟨g, rfl⟩),
      fun i => (MulAction.orbitRel G I).symm (Quotient.mk_out i)⟩
  choose c hc using r2
  refine ⟨fun i => b (c i) (y (r i)), fun i => by simpa only [hc] using hP (c i) _ _ (hy (r i)), fun g i => ?_⟩
  have := hs (r i) ((c (g • i))⁻¹ * (g * c i)) (by rw [mul_smul, mul_smul, hc, inv_smul_eq_iff, ← r1 g, hc])
  beta_reduce
  conv_rhs => rw [r1, ← this, ← hb, mul_inv_cancel_left, hb]

theorem glue {G I : Type} [Group G] [MulAction G I] [Fintype I] {e : I → D} (he : CompleteOrthogonalIdempotents e)
    (β : G → D →+* D) (hβ : ∀ g h y, β (g * h) y = β g (β h y)) (be : ∀ g i, β g (e i) = e (g • i))
    (M : I → Matrix (Fin n) (Fin n) D) (bM : ∀ g i, (M i).map (β g) = M (g • i))
    (v : I → Fin n → D) (bv : ∀ g i l, Associated (v (g • i) l) (β g (v i l)))
    (ex : ∀ i, ∃ Q, Right (M i) (v i) Q ∧ ∀ g, g • i = i → Q.map (β g) = Q)
    (𝒜 : Matrix (Fin n) (Fin n) D) (h𝒜 : ∀ a b, 𝒜 a b = ∑ i, e i * M i a b) :
    ∃ H H' : GL (Fin n) D, 𝒜 = H.val * (diagonal fun l => ∑ i, e i * v i l) * H'.val ∧ ∀ g, H'.val.map (β g) = H'.val := by
  obtain ⟨Q, hQ, eq⟩ := exists_equivariant (fun g (Q : Matrix (Fin n) (Fin n) D) => Q.map (β g))
    (fun g h Q => Matrix.ext fun _ _ => hβ _ _ _) (fun i => Right (M i) (v i)) (fun g i Q h => bM g i ▸ h.map (β g) (bv g i)) ex
  choose uQ P uP hP using hQ
  obtain ⟨Φ, hΦ⟩ := PadicHodge.Mv.glue he n
  have u := (Pi.isUnit_iff.2 uP).map Φ
  have u' := (Pi.isUnit_iff.2 uQ).map Φ
  refine ⟨u.unit, u'.unit, ?_, fun g => ?_⟩
  · have d : (diagonal fun l => ∑ i, e i * v i l) = Φ fun i => diagonal (v i) := by
      ext a b
      by_cases e : a = b <;> simp [hΦ, e]
    rw [u.unit_spec, u'.unit_spec, d, ← _root_.map_mul, ← _root_.map_mul]
    ext a b
    simp only [hΦ, Pi.mul_apply, ← hP, h𝒜]
  · ext a b
    rw [u'.unit_spec, map_apply, hΦ, map_sum]
    refine Fintype.sum_equiv (MulAction.toPerm g) _ _ fun i => ?_
    rw [_root_.map_mul, be, MulAction.toPerm_apply, ← eq, map_apply]

open Polynomial PadicHodge Classical in
theorem family (hS : T.SmithF) {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] (q : ℚ →+* V) (α : K → V →+* V)
    (pr : R →+* V) {ξ : V} (irr : Irreducible ξ) (ξ' : fix α) (hξ : Associated ξ ξ'.1) {N : ℕ}
    (d : Fin N → R) (a : Fin N → ℕ) (act : Fin N → Prop) (h : Fin (N + 1) → Matrix (Fin n) (Fin n) R[X]) (lam : Fin n → ℕ)
    (hd : ∀ i, pr (d i) ∈ fix α) (hh : ∀ i a b k, pr ((h i a b).coeff k) ∈ fix α)
    (h1 : ∀ i, (act i → pr (d i) = ξ') ∧ (¬ act i → IsUnit (pr (d i))))
    (h2 : ∀ l, lam l = (Finset.univ.filter fun i => act i ∧ l.val < a i).card)
    (ends : ∀ s : R, s = 0 ∨ s = 1 → ∀ (W : Type) [CommRing W] [IsDomain W] [ValuationRing W] (ι : W →+* V) (x : W), ι x = ξ' →
      (∀ y : W, y ≠ 0 → ∃ (k : ℕ) (u : Wˣ), y = x ^ k * u) → ∀ M : Matrix (Fin n) (Fin n) W,
      M.map ι = ((tup h fun i => Dm n (C (d i)) (a i)).map (evalRingHom s)).map pr →
      ∃ P Q : GL (Fin n) W, M = P.val * diagonal (fun l => x ^ lam l) * Q.val) :
    ∃ F : V[X], IsUnit (F.eval 0) ∧ IsUnit (F.eval 1) ∧ ∀ (D : Type) [CommRing D] (j : V →+* D) (s : D) (β : K → D →+* D),
      (∀ k v, β k (j v) = j (α k v)) → (∀ k, β k s = s) → IsUnit (F.eval₂ j s) →
      ∃ Q, Right ((tup h fun i => Dm n (C (d i)) (a i)).map (eval₂RingHom (j.comp pr) s)) (fun l => j ξ ^ lam l) Q ∧
        ∀ k, Q.map (β k) = Q := by
  have irr' := hξ.irreducible irr
  have : IsDiscreteValuationRing (fix α) := .ofHasUnitMulPowIrreducibleFactorization
    ⟨ξ', fix_irr irr', fun {x} hx => let ⟨k, u, e⟩ := fix_nf irr' x hx; ⟨k, u, e.symm⟩⟩
  let _ : Algebra ℚ (fix α) := (q.codRestrict (fix α) fun r => mem_fix.2 fun k =>
    RingHom.congr_fun (Subsingleton.elim ((α k).comp q) q) r).toAlgebra
  have : ∀ i a b, ∃ f : (fix α)[X], f.map (fix α).subtype = (h i a b).map pr := fun i a b =>
    (mem_lifts _).1 ((lifts_iff_coeff_lifts _).2 fun k => ⟨⟨_, hh i a b k⟩, (coeff_map _ _).symm⟩)
  choose h' hh' using this
  have et : (tup (fun i => Matrix.of (h' i)) fun i => Dm n (C (⟨_, hd i⟩ : fix α)) (a i)).map (mapRingHom (fix α).subtype) =
      (tup h fun i => Dm n (C (d i)) (a i)).map (mapRingHom pr) := by
    rw [Mv.sumCharTensor_map (mapRingHom pr) _ _ _ (fun _ => rfl) fun _ => map_C _]
    exact Mv.sumCharTensor_map _ _ _ _ (fun i => Matrix.ext (hh' i)) fun _ => map_C _
  replace et := fun a b => congrFun₂ et a b
  simp only [map_apply, coe_mapRingHom] at et
  obtain ⟨F, F0, F1, F2⟩ := hS (fix α) ξ' n N (fun i => ⟨_, hd i⟩) a act (fun i => .of (h' i)) lam 0 1 (fix_irr irr')
    (fun i => ⟨fun e => .of_eq (Subtype.ext ((h1 i).1 e)), fun e => fix_unit ((h1 i).2 e)⟩) h2 (by
      rintro _ (rfl | rfl)
      · refine ends 0 (.inl rfl) _ (fix α).subtype ξ' rfl (fix_nf irr') _ (Matrix.ext fun a b => ?_)
        simp only [map_apply, coe_evalRingHom, ← eval_zero_map, et]
      · refine ends 1 (.inr rfl) _ (fix α).subtype ξ' rfl (fix_nf irr') _ (Matrix.ext fun a b => ?_)
        simp only [map_apply, coe_evalRingHom, ← eval_one_map, et])
  refine ⟨F.map (fix α).subtype, by rw [eval_zero_map]; exact F0.map _, by rw [eval_one_map]; exact F1.map _, fun D _ j s β bj bs hu => ?_⟩
  obtain ⟨f, hf⟩ : ∃ f : (fix α)[X] →+* fix β, ∀ P, (fix β).subtype (f P) = (P.map (fix α).subtype).eval₂ j s :=
    ⟨eval₂RingHom (j.restrict (fix α) (fix β) fun v hv => mem_fix.2 fun k => by rw [bj, mem_fix.1 hv]) ⟨s, mem_fix.2 bs⟩,
      fun P => by rw [eval₂_map, coe_eval₂RingHom, hom_eval₂]; rfl⟩
  obtain ⟨H, H', e⟩ := F2 _ f (fix_unit (by rwa [← hf] at hu))
  refine ⟨H'.val.map (fix β).subtype, ?_, fun k => Matrix.ext fun a b => mem_fix.1 (H'.val a b).2 k⟩
  convert Right.map ⟨H'.isUnit, _, H.isUnit, e⟩ (fix β).subtype (v' := fun l => j ξ ^ lam l) fun l => ?_ using 1
  · ext a b
    simp only [map_apply, hf, et, eval₂_map, coe_eval₂RingHom]
  · rw [map_pow, hf, map_C, eval₂_C]
    exact (hξ.map j).pow_pow

end ArtinAllFields.EF.EveryFieldAutomorphy.LocalPath.FixedSmithForm
