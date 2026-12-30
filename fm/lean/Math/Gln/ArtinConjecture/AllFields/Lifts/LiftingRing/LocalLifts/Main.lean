import Gln.ArtinConjecture.AllFields.Lifts.LiftingRing.LocalLifts.LocalHomomorphisms
import Gln.ArtinConjecture.AllFields.Lifts.LiftingRing.LocalLifts.RegularCentralizer
import Gln.ArtinConjecture.AllFields.Lifts.LiftingRing.Restriction.FlagsAndCharts
noncomputable section
namespace ArtinAllFields.GaloisLifts.LiftingRing.LocalLifts
open ArtinSoluble ArtinSoluble.CA Gal IsLocalRing Function
variable {p n : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {b : Base F} {S T : F.Lev} {v : F.Prime} {A R R' : Type} [CommRing A] [CommRing R] [CommRing R']

theorem isFlagged_point_of_unramified (f : 𝒴 n b S →+* R) (u : ∀ v ∈ b.ram, (pt f).x (tau v) = 1 ∧ (pt f).x (sigma v) = 1) (l : ∀ v ∈ S.primes, Deep v → v ∈ T.primes) :
    letI := f.toAlgebra; IsFlagged T (𝒴 n b S) (pt f) := by
  let _ := f.toAlgebra
  have H := isLift_pt f
  have G := H.isFlagged_of_kappa_eq_one fun w m => (TriangularMonoid.of (pt f).t).injective (by simpa [u w (b.null_le m)] using (H.tau_pow (b.null_le m)).symm)
  refine { G with unr := ?_ }
  rintro g ⟨w, o, i⟩
  by_cases r : b.Ram S (F.prime w); swap
  · exact H.unr g ⟨w, r, i⟩
  replace o : F.prime w ∉ T.primes := fun a => o (place_mem.1 (T.mem_primes.1 a))
  have nw := Univ.not_wild o
  have m := (r.2.resolve_left nw).resolve_left fun d => o (l _ (S.mem_primes.2 r.1) d)
  let x : F.G →* TriangularMonoid (pt f).t := ⟨⟨fun g => TriangularMonoid.of _ ((pt f).x g), G.one⟩, G.mul⟩
  have cl : IsClosed {g | (pt f).x g = 1} := by
    simp only [eq_iff_elementCoord_eq, Set.setOf_forall]
    refine isClosed_iInter fun i => ⟨IsCont.isOpen_ne (A := 𝒴 n b S) (h := fun g => cd ((pt f).x g) i) ?_ _⟩
    cases i; exacts [G.cont_y _ _, G.cont_e _]
  let c : F.G := ⟨_, F.mover_mem w⟩
  have i' : ↑(c * g * c⁻¹) ∈ (F.prime w).place.I := by rw [← F.mover_smul]; exact Place.conj_mem_I_smul.2 i
  have : c * g * c⁻¹ ∈ x.ker := mem_of_dvd (g := ⟨c * g * c⁻¹, Place.I_le_D _ i'⟩) nw (x.ker.subgroupOf _) (cl.preimage continuous_subtype_val)
    (fun g i z => (tame_ker f nw i z).2) (tau_in nw) (u _ m).1 i' (tau_dvd nw i')
  rwa [x.normal_ker.mem_comm_iff, inv_mul_cancel_left] at this

theorem isTame_pt (f : 𝒴 n b S →+* R) (hp : IsNilpotent (p : R)) (m : v ∈ b.ram) {φ : F.G} (fr : v.place.IsFrob F.G φ)
    (z : ((pt f).x (sigma v)).map (Ideal.Quotient.mk (nilradical R)) = 1) :
    IsTame b (pt f).t v φ ((pt f).x φ) ((pt f).x (tau v)) ((pt f).x (sigma v)) := by
  let _ := f.toAlgebra
  have H := isLift_pt f
  obtain ⟨w, d⟩ := b.shallow v m
  have tk (g : Dec v) := tame_ker f w (g := g)
  generalize pt f = P at *
  refine ⟨?_, fun o => ?_, H.dets v m, ?_⟩
  · rw [sigma]; induction Δ v with
    | zero => simp [H.one]
    | succ k ih => rw [pow_succ, H.mul_y, ih, opow_succ]
  · rw [H.tau_pow m, kappa, ← H.mul, b.carry_ram m (tau_mem w) (inv_mem (tau_mem w))]; simp [o, H.one]
  obtain ⟨a, ord⟩ := exists_order hp P.t (map_eq_iff.1 (z.trans (El.map_one _).symm))
  have pow (k : ℕ) : TriangularMonoid.of P.t (P.x (sigma v)) ^ k = TriangularMonoid.of P.t (P.x (sigma v ^ k)) := by induction k with
    | zero => simp [H.one]
    | succ k ih => rw [pow_succ, pow_succ, H.mul_of (.inr (sigma_ker m)), ih, TriangularMonoid.of_groupMul]
  obtain ⟨e, dvd⟩ : ∃ e : ℕ, (Δ v * p ^ a : ℤ_[p]) ∣ ep (v := v) ⟨φ, fr.mem_D⟩ - 1 - Δ v * e := by
    obtain ⟨x, k⟩ := Δ_dvd d ⟨φ, fr.mem_D⟩
    exact ⟨x.appr a, by rw [k, ← mul_sub]; exact mul_dvd_mul_left _ (Ideal.mem_span_singleton.1 (x.appr_spec a))⟩
  obtain ⟨ν, i, eq, tν⟩ := exists_conj w (tau_in w) ⟨φ, fr.mem_D⟩ (1 + Δ v * e)
  have cl : IsClosed ((H.ker.map F.G.subtype).comap F.G.subtype : Set F.G) := H.closed_ker.preimage continuous_subtype_val
  rw [Subgroup.comap_map_eq_self_of_injective F.G.subtype_injective] at cl
  have k : ν.1 ∈ H.ker := mem_of_dvd w (H.ker.subgroupOf _) (cl.preimage continuous_subtype_val) tk (pow_mem (pow_mem (tau_in w) (Δ v)) (p ^ a))
    ⟨pow_mem (sigma_ker m) _, (pow _).symm.trans ord⟩ i (by
      rw [← pow_mul, tameCocycle_pow_of_mem_inertia w (tau_in w), tν]; push_cast; rw [← sub_sub]; exact mul_dvd_mul_right dvd _)
  rw [pow_add, pow_one, pow_mul] at eq
  replace eq : φ * tau v = tau v * sigma v ^ e * ν * φ := congrArg Subtype.val eq
  have se := pow_mem (sigma_ker m) e
  have car (κ) : b.carry P.t κ φ (tau v) = b.carry P.t κ (tau v * sigma v ^ e * ν) φ := by
    unfold Base.carry
    refine congrArg _ (congrArg _ (congrArg _ (congrArg _ (Finset.filter_congr fun u o => ?_))))
    simp only [b.r_mul u o, b.mem_ker.1 se u o, b.mem_ker.1 k.1 u o, add_zero, Nat.mod_eq_of_lt (b.r_lt o _)]
    rw [add_comm]
  refine ⟨a, e, ord, dvd, ?_⟩
  rw [← TriangularMonoid.of_groupMul, ← H.mul, car, eq, H.mul, H.mul_of (.inr k.1), k.2, groupMul_one, H.mul_of (.inr se), pow]; rfl

variable {π : R →+* R'} {f : 𝒴 n b S →+* R'} {t : Fin n → R} {κ : F.Prime → El n R}

theorem map_surj (su : Surjective π) (g : El n R') : ∃ c : El n R, c.map π = g :=
  (exists_forall_cd_of_forall_exists fun i => su (cd g i)).imp fun c e => eq_iff_elementCoord_eq.2 fun i => (cd_map_apply ..).trans (e i)

theorem exists_element_map_eq_of_surjective (su : Surjective π) {g : El n R'} {y : Mat n R} (h : y.map π = g.y) : ∃ e, El.map π ⟨y, e⟩ = g :=
  (su.comp_left g.e).imp fun _ => El.ext h

theorem η_zero (h : ¬ (b.Chart v ∧ v.place ∈ S)) : π ∘ (0 : Fin (n + 1) → R) = (pt f).η v := by
  let _ := f.toAlgebra
  rw [(isLift_pt f).η_zero v h]; ext; simp

theorem reduces_tame (w : ¬ Wild v) {c : F.G → El n R} {η} (e : π ∘ η = (pt f).η v) (r : ∀ g ∈ Dec v, (c g).map π = (pt f).x g) : Reduces π (pt f) v c η := by
  let _ := f.toAlgebra
  exact ⟨e, fun g m => by rw [GPt.loc, (isLift_pt f).k_tame v w, one_unipotentConj, r g m]⟩

theorem map_chart (η) (y : Mat n R) : (1 + orderPolyShift t η y).map π = 1 + orderPolyShift (π ∘ t) (π ∘ η) (y.map π) := by
  rw [Matrix.map_add _ π.map_add, map_orderPolyShift]; simp

namespace IsThickeningDatum
variable [Algebra A R] [IsCNL A] [ResFin p A] [IsLocalRing R] [IsArtinianRing R] [IsLocalRing R'] (h : IsThickeningDatum A π f t κ)
include h

theorem exists_deep (d : Deep v) (m : v.place ∈ S) {X Φ : El n R} {η} (co : Commute (TriangularMonoid.of t X) (TriangularMonoid.of t Φ)) (eX : X.map π = (pt f).x (tau v))
    (eΦ : Φ.map π = (pt f).x (frob v)) (e : π ∘ η = (pt f).η v) (ch : b.Chart v → X.y = 1 + orderPolyShift t η Φ.y) (z : ¬ b.Chart v → η = 0) :
    ∃ c, IsLocal b S A t κ v c η ∧ Reduces π (pt f) v c η ∧ c (frob v) = Φ ∧ c (tau v) = X := by
  obtain ⟨c, C, r, k, -⟩ := h.lift_basis (nat_x n b S v) (basis_deep d) (by simp) (by simp) ![X, Φ] (Fin.forall_fin_two.2 ⟨eX, eΦ⟩)
    (by simp [Fin.forall_fin_two, co, co.symm])
  obtain rfl : c (tau v) = X := k 0
  obtain rfl : c (frob v) = Φ := k 1
  exact ⟨c, ⟨C.one, C.mul, C.cont_y, C.cont_e, fun a => (a ⟨m, .inr (.inl d)⟩).elim, d.not_wild.elim, d.not_wild.elim, fun a => ((b.shallow v a).2 d).elim, ch,
    fun a => z fun k => a ⟨k, m⟩⟩, reduces_tame d.not_wild e r, rfl, rfl⟩

variable (su : Surjective π)
include su

theorem exists_frob (hb : b.lev ≤ S) (m : v ∉ b.ram) (w : ¬ Wild v) (l : Deep v → v ∉ b.loose) {Φ : El n R} (red : Φ.map π = (pt f).x (frob v)) :
    ∃ c η, IsLocal b S A t κ v c η ∧ Reduces π (pt f) v c η ∧ c (frob v) = Φ := by
  let _ := f.toAlgebra
  by_cases d : Deep v ∧ v.place ∈ S
  · obtain ⟨η, e⟩ : ∃ η, π ∘ η = (pt f).η v := su.comp_left _
    obtain ⟨u, eX⟩ := exists_element_map_eq_of_surjective su (g := (pt f).x (tau v)) (y := 1 + orderPolyShift t η Φ.y) (by rw [map_chart, e, h.ht, (isLift_pt f).chart v ⟨d.1, l d.1⟩, ← red]; rfl)
    obtain ⟨c, a, r, k, -⟩ := h.exists_deep d.1 d.2 (groupLaw_comm_of_mem_adjoin t (g := ⟨1 + orderPolyShift t η Φ.y, u⟩) Φ.y (Subalgebra.add_mem _ (Subalgebra.one_mem _) (orderPolyShift_mem t η Φ.y))
      (Algebra.self_mem_adjoin_singleton _ _)) eX red e (fun _ => rfl) fun a => (a ⟨d.1, l d.1⟩).elim
    exact ⟨c, η, a, r, k⟩
  have nr : ¬ b.Ram S v := fun a => d ⟨(a.2.resolve_left w).resolve_right m, a.1⟩
  obtain ⟨c, C, r, k, z⟩ := h.lift_basis (nat_x n b S v) (basis_frob (φ := decompositionFrobenius v) (isFrob_frob v))
    (fun u o g i => (not_and_or.1 d).elim (fun d => b.r_other u o v (fun e => m (e ▸ b.null_le o)) g g.2 (.inr (in_tors w d i)))
      fun s => b.r_unr u o g ⟨v.place, fun a => s (hb a), i⟩)
    (fun g i => (isLocLift_universalLift n b S).unr g ⟨v.place, by simpa using nr, i⟩) (fun _ => Φ) (fun _ => red) fun _ _ => .refl _
  exact ⟨c, 0, ⟨C.one, C.mul, C.cont_y, C.cont_e, fun _ g i => z ⟨g, Place.I_le_D _ i⟩ i, w.elim, w.elim, m.elim,
    fun _ => by simp [show c (tau v) = 1 from z _ (tau_in w), orderPolyShift], fun _ => rfl⟩, reduces_tame w (η_zero fun a => d ⟨a.1.1, a.2⟩) r, k 0⟩

theorem exists_loose (hb : b.lev ≤ S) (d : Deep v) (l : v ∈ b.loose) (r : Regular (pt ((residue R').comp f)) v) :
    ∃ c η, IsLocal b S A t κ v c η ∧ Reduces π (pt f) v c η := by
  let _ := f.toAlgebra
  have := su.isArtinianRing
  obtain ⟨g, m, sep⟩ := r
  obtain ⟨G, eG⟩ := map_surj su ((pt f).x g)
  have ex (k : Dec v) : ∃ X : El n R, X.map π = (pt f).x k ∧ Ot.of t X.y ∈ Algebra.adjoin R {Ot.of t G.y} := by
    obtain ⟨η, e⟩ := exists_orderPolyShift (z := ((pt f).x k).y) (sep_of_map (t := (pt f).t) (y := ((pt f).x g).y) residue_surjective sep) (by
      rw [← (isLift_pt f).mul_y, ← (isLift_pt f).mul_y, show g * k = k * g from congrArg Subtype.val (comm_deep d ⟨g, m⟩ k)])
    obtain ⟨η, rfl⟩ : ∃ η', π ∘ η' = η := su.comp_left _
    obtain ⟨u, eX⟩ := exists_element_map_eq_of_surjective su (g := (pt f).x k) (y := orderPolyShift t η G.y) (by rw [map_orderPolyShift, h.ht, e, ← eG]; rfl)
    exact ⟨_, eX, orderPolyShift_mem t η G.y⟩
  choose X e m using ex
  obtain ⟨c, a, r, -⟩ := h.exists_deep d (S.mem_primes.1 (primes_subset.2 hb (b.loose_le l))) (groupLaw_comm_of_mem_adjoin t _ (m (decompositionTameGenerator d.not_wild)) (m (decompositionFrobenius v))) (e _) (e _)
    (η_zero fun a => a.1.2 l) (fun a => (a.2 l).elim) fun _ => rfl
  exact ⟨c, 0, a, r⟩

theorem exists_diag (w : Wild v) : ∃ d, IsLocal b S A t κ v d 0 ∧ ∀ g ∈ Dec v, (∀ i, π ((d g).y i i) = (pt f).δ v i g) ∧ π ∘ (d g).e = ((pt f).loc v g).e := by
  obtain ⟨m, g, B⟩ := basis_tors v
  have D : Pres.Adm (n := n) (up v) 0 0 := .inl rfl
  have nr (m : v ∈ b.ram) := (b.shallow v m).1 w
  choose γ e using fun i => map_surj su (((universalLift n b S).loc v (g i)).map f)
  obtain ⟨c, C, r, k, z⟩ := h.lift_basis (nat_diag n b S v w) B (fun u o g i => b.r_other u o v (fun e => nr (e ▸ b.null_le o)) g g.2 (.inr i))
    (fun g i => have k := (isLocLift_universalLift n b S).tors v w g i; Pres.proj_eq_one.2 ⟨k.1, (k.1 0).trans (Matrix.one_apply_eq _).symm, k.2⟩)
    (fun i => Pres.proj 0 0 (γ i)) (fun i => by rw [Pres.map_proj, Pres.map_proj, e]) fun _ _ => D.comm rfl rfl
  have t1 : (1 : El n R).y ∈ tri n R (up v) := by simpa using D.proj_tri (1 : El n R)
  have tr : ∀ g : Dec v, (c g).y ∈ tri n R (up v) := by
    refine B.gen _ ?_ (by rwa [← C.one] at t1) (fun x y a a' => ?_) ?_
    · simp only [mem_tri, Set.setOf_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun k => isClosed_iInter fun _ => (C.cont_y i k).isClosed_zero
    · have := (triangularAlgebraMul_mem_triangular t a a').1
      rwa [← groupMul_y_eq_algebraMul, ← C.mul x x.2 y y.2, groupMul_y_eq_algebraMul, b.carry_y fun w m => (h.hκ w m).1, orderMul_one] at this
    · rintro x (m | ⟨i, rfl⟩)
      exacts [z x m ▸ t1, k i ▸ D.proj_tri _]
  refine ⟨c, ⟨C.one, C.mul, C.cont_y, C.cont_e, fun a => (a ⟨S.mem_primes.1 (w.mem S), .inl w⟩).elim, fun _ g m => tr ⟨g, m⟩,
    fun _ g m => by simp [show c g = 1 from z ⟨g, m.1⟩ m], fun m => (nr m).elim, fun a => (a.1.not_wild w).elim, fun _ => rfl⟩, fun g m => ?_⟩
  have : (c g).map π = Pres.proj 0 0 ((pt f).loc v g) := by rw [r g m, Pres.map_proj, GPt.loc, map_uconj]; rfl
  exact ⟨fun i => (congrArg (·.y i i) this).trans (Pres.proj_diag i), congrArg El.e this⟩

theorem existsUnique_chart (c : b.Chart v) (r : Regular (pt ((residue R').comp f)) v) {Φ X : Mat n R} (e : triangularAlgebraMul t Φ X = triangularAlgebraMul t X Φ)
    (red : Φ.map π = ((pt f).x (frob v)).y ∧ X.map π = ((pt f).x (tau v)).y) : ∃! η, π ∘ η = (pt f).η v ∧ X = 1 + orderPolyShift t η Φ := by
  have key {k : Type} [Field k] (z : 𝒴 n b S →+* k) (r : Regular (pt z) v) : ((pt z).mat (frob v)).charpoly.Separable := by
    let _ := z.toAlgebra
    have H := isLift_pt z
    generalize pt z = P at *
    obtain ⟨g, m, sep⟩ := r
    let W := Algebra.adjoin k {Ot.of P.t (P.x (frob v)).y}
    refine sep_of_mem sep ((basis_deep c.1).gen (fun g => Ot.of P.t (P.x g).y ∈ W) ?_ (by simp [H.one]) (fun x y a a' => by simpa [H.mul_y] using mul_mem a a') ?_ ⟨g, m⟩)
    · have ct : IsCont (𝒴 n b S) fun g => (P.x g).y := IsCont.pi (X := Fin (n + 1) → k) fun i => IsCont.pi (H.cont_y i)
      clear_value W
      exact (ct.isClosed_mem ((W.toSubmodule.comap (Ot.of P.t).toLinearMap).restrictScalars (𝒴 n b S))).preimage (continuous_subtype_val (p := (· ∈ Dec v)))
    · rw [Set.empty_union, Set.forall_mem_range, Fin.forall_fin_two]
      exact ⟨show Ot.of P.t (P.x (tau v)).y ∈ W by rw [H.chart v c, map_add, Ot.of_one]; exact W.add_mem W.one_mem (orderPolyShift_mem _ _ _), Algebra.self_mem_adjoin_singleton _ _⟩
  let _ := f.toAlgebra
  have := su.isArtinianRing
  have s' := sep_of_map (t := (pt f).t) (y := ((pt f).x (frob v)).y) residue_surjective (key ((residue R').comp f) r)
  have s := sep_of_map (t := t) (y := Φ) su (by rwa [h.ht, red.1])
  obtain ⟨η, k⟩ := exists_orderPolyShift (n := n) (R := R) (z := X - (1 : Mat n R)) s (Commute.sub_right (a := Ot.of t Φ) (b := Ot.of t X) e (.one_right _))
  rw [sub_eq_iff_eq_add'] at k
  refine ⟨η, ⟨LiftRestriction.orderPolyShift_inj s' (add_left_cancel (a := 1) ?_), k⟩, fun η' a => LiftRestriction.orderPolyShift_inj s (add_left_cancel (a.2.symm.trans k))⟩
  rw [← (isLift_pt f).chart v c, ← red.2, k, map_chart, h.ht, red.1]

end IsThickeningDatum
end ArtinAllFields.GaloisLifts.LiftingRing.LocalLifts
