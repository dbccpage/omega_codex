import Gln.ArtinConjecture.AllFields.Lifts.LiftingRing.LocalLifts.DecompositionGroup
import Gln.ArtinConjecture.AllFields.Lifts.LiftingRing.LocalLifts.ProPSubgroup
noncomputable section
namespace ArtinAllFields.GaloisLifts.LiftingRing.LocalLifts
open ArtinSoluble ArtinSoluble.CA Gal Topology IsLocalRing Function
variable {p n : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {b : Base F} {S : F.Lev} {v w : F.Prime} {A R R' : Type} [CommRing A] [CommRing R] [CommRing R']

variable (n b S) in
theorem isLocallyConstant_universalLift_mod_pow (k : ℕ) : IsLocallyConstant fun g => ((universalLift n b S).x g).map (Ideal.Quotient.mk (maximalIdeal _ ^ k)) := by
  simp only [IsLocallyConstant.iff_eventually_eq, map_eq_iff, Filter.eventually_all]
  rintro g (i | j)
  exacts [isCont_self_iff.1 ((isLocLift_universalLift n b S).cont_y i.1 i.2) k g, isCont_self_iff.1 ((isLocLift_universalLift n b S).cont_e j) k g]

variable (n b S) in
theorem universalLift_map_residue_eq_one (g) : ((universalLift n b S).x g).map (Ideal.Quotient.mk (maximalIdeal _)) = 1 :=
  (map_eq_iff.2 (by rintro (i | j); exacts [(isLocLift_universalLift n b S).mem (.y g i.1 i.2), (isLocLift_universalLift n b S).mem (.e g j)])).trans (El.map_one _)

variable (b S) in
theorem universalLift_t_mem_maximalIdeal (j) : (universalLift n b S).t j ∈ maximalIdeal _ := by simpa [GPt.coord, Frame.o] using (isLocLift_universalLift n b S).mem (.t j)

theorem tame_ker (f : 𝒴 n b S →+* R) (w : ¬ Wild v) {g : Dec v} (i : g ∈ InertiaInDecomposition₂ v) (z : tm g = 0) : g.1 ∈ b.hom.ker ∧ (pt f).x g = 1 := by
  have key (k : ℕ) : g.1 ∈ b.hom.ker ∧ ((universalLift n b S).x g).map (Ideal.Quotient.mk (maximalIdeal _ ^ k)) = 1 := by
    have U := isLocLift_universalLift n b S
    have H : IsLift b S (𝒴 n b S) ((universalLift n b S).map (Ideal.Quotient.mk (maximalIdeal _ ^ k))) := U.1.map (Ideal.Quotient.mkₐ _ _)
    have N : IsNilLift b S ((universalLift n b S).map (Ideal.Quotient.mk (maximalIdeal _ ^ k))) :=
      ⟨{ H with
        cont_y := fun i l => .of_isLocallyConstant ((isLocallyConstant_universalLift_mod_pow n b S k).comp (·.y i l))
        cont_e := fun j => .of_isLocallyConstant ((isLocallyConstant_universalLift_mod_pow n b S k).comp (·.e j)) }, nil_mk U.p_mem k, fun c => by
        have := nil_mk (U.mem c) k
        rw [← Univ.map_o (b := b.frame) (n := n) (f := Ideal.Quotient.mk (maximalIdeal (𝒴 n b S) ^ k))]; cases c <;> exact this⟩
    obtain ⟨a, e⟩ := N.galPExt.pow_mem
    exact (Subgroup.mem_map_iff_mem (K := N.1.ker) F.G.subtype_injective).1
      (mem_of_open w i z ((N.1.ker.map F.G.subtype).comap (emb v)) (N.galPExt.isOpen.preimage (emb_closed v).continuous) (e _ g.1.2))
  refine ⟨(key 0).1, (congrArg (El.map f) (eq_iff_elementCoord_eq.2 fun i => sub_eq_zero.1 ?_ : (universalLift n b S).x g = 1)).trans (El.map_one f)⟩
  exact (Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal _).ne_top).le (Ideal.mem_iInf.2 fun k => map_eq_iff.1 ((key k).2.trans (El.map_one _).symm) i)

theorem r_one (m : w ∈ b.null) : b.r w 1 = 0 := b.mem_ker.1 (one_mem _) w m

theorem r_add (m : w ∈ b.null) (g h) : (b.r w (g * h) : ℤ_[p]) = b.r w g + b.r w h - Δ w * if Δ w ≤ b.r w g + b.r w h then 1 else 0 := by
  have := b.r_lt m g; have := b.r_lt m h
  rw [b.r_mul w m]; split_ifs with l
  · rw [Nat.mod_eq_sub_mod l, Nat.mod_eq_of_lt (by omega), Nat.cast_sub l]; simp
  · rw [Nat.mod_eq_of_lt (by omega)]; simp

theorem sigma_ker (m : v ∈ b.ram) : sigma v ∈ b.hom.ker := (map_pow b.hom ..).trans <| funext fun w => by
  change Δ v • (b.r w (tau v) : ZMod (Δ w.1)) = 0
  by_cases e : v = w
  · simp [e]
  · simp [b.r_other w w.2 v e _ (tau_mem (b.shallow v m).1) (.inl m)]

theorem central {t : Fin n → R} {c : El n R} (y : c.y = 1) (g : TriangularMonoid t) : Commute g (TriangularMonoid.of t c) :=
  groupLaw_comm_of_mem_adjoin t (g := g) (h := c) _ (Algebra.self_mem_adjoin_singleton _ _) (by rw [y]; exact one_mem _)

variable (v) in
structure IsNat (x : F.G → El n (𝒴 n b S)) : Prop where
  one : x 1 = 1
  mul : ∀ g ∈ Dec v, ∀ h ∈ Dec v, groupLaw₂ (universalLift n b S).t (x (g * h)) (b.carry (universalLift n b S).t (kappa (universalLift n b S).t (universalLift n b S).x) g h) = groupLaw₂ (universalLift n b S).t (x g) (x h)
  nat : ∀ I g h, ((universalLift n b S).x g).map (Ideal.Quotient.mk I) = ((universalLift n b S).x h).map (Ideal.Quotient.mk I) → (x g).map (Ideal.Quotient.mk I) = (x h).map (Ideal.Quotient.mk I)

theorem IsNat.res {x : F.G → El n (𝒴 n b S)} (X : IsNat v x) (g) : (x g).map (Ideal.Quotient.mk (maximalIdeal _)) = 1 := by
  rw [X.nat _ g 1 (by rw [universalLift_map_residue_eq_one, universalLift_map_residue_eq_one]), X.one, El.map_one]

theorem IsNat.cont {x : F.G → El n (𝒴 n b S)} (X : IsNat v x) (i) : IsCont (𝒴 n b S) fun g : Dec v => cd (x g) i :=
  isCont_self_iff.2 fun k g => (((isLocallyConstant_universalLift_mod_pow n b S k).comp_continuous continuous_subtype_val).eventually_eq g).mono fun _ e => map_eq_iff.1 (X.nat _ _ _ e) i

section
variable (n b S v)
theorem nat_x : IsNat v (universalLift n b S).x := ⟨(isLocLift_universalLift n b S).one, fun g _ h _ => (isLocLift_universalLift n b S).mul g h, fun _ _ _ => id⟩

theorem nat_loc : IsNat v ((universalLift n b S).loc v) := by
  have U := isLocLift_universalLift n b S
  refine ⟨by rw [GPt.loc, U.one, (U.uni v).uconj_one], fun g _ h _ => ?_, fun I g h e => by simp only [GPt.loc, map_uconj, e]⟩
  simp only [GPt.loc]
  rw [← (U.uni v).uconj_gmul_distrib, ← U.mul]
  apply (TriangularMonoid.of (universalLift n b S).t).injective
  simp only [unipotentConj, TriangularMonoid.of_groupMul, mul_assoc]
  rw [(central (b.carry_y fun w _ => U.1.kappa_y w) _).eq]

theorem nat_diag (w : Wild v) : IsNat v fun g => Pres.proj 0 0 ((universalLift n b S).loc v g) := by
  have U := isLocLift_universalLift n b S
  have X := nat_loc n b S v
  have D : Pres.Adm (n := n) (up v) 0 0 := .inl rfl
  have k {c : El n (𝒴 n b S)} (y : c.y = 1) : c.y ∈ tri n _ (up v) ∧ Pres.proj 0 0 c = c := by
    obtain ⟨_, e⟩ := c; obtain rfl := y
    have : Pres.proj 0 0 ⟨1, e⟩ = ⟨1, e⟩ := El.ext (congrArg El.y (Pres.proj_one (n := n) (R := 𝒴 n b S) (a := 0) (c := 0)) :) rfl
    exact ⟨this ▸ D.proj_tri _, this⟩
  refine ⟨by rw [X.one, Pres.proj_one], fun g a h c => ?_, fun I g h e => by simp only [Pres.map_proj, X.nat I g h e]⟩
  have k := k (b.carry_y (t := (universalLift n b S).t) (g := g) (h := h) fun w _ => U.1.kappa_y w)
  rw [← D.proj_groupMul (U.tri v w g a) (U.tri v w h c), ← X.mul g a h c, D.proj_groupMul (U.tri v w _ (mul_mem a c)) k.1, k.2]
end

variable [Algebra A R] {π : R →+* R'} {f : 𝒴 n b S →+* R'} {t : Fin n → R} {κ : F.Prime → El n R}

variable (b v A t κ) in
structure IsCarryHom (c : F.G → El n R) : Prop where
  one : c 1 = 1
  mul : ∀ g ∈ Dec v, ∀ h ∈ Dec v, groupLaw₂ t (c (g * h)) (b.carry t κ g h) = groupLaw₂ t (c g) (c h)
  cont_y : ∀ i k, IsCont A fun g : Dec v => (c g).y i k
  cont_e : ∀ j, IsCont A fun g : Dec v => (c g).e j

variable (A π f t κ) in
structure IsThickeningDatum : Prop where
  range : f.range ≤ (π.comp (algebraMap A R)).range
  ht : π ∘ t = (pt f).t
  hκ : ∀ w ∈ b.null, (κ w).y = 1 ∧ (κ w).map π = kappa (pt f).t (pt f).x w

namespace IsThickeningDatum
variable [IsCNL A] [ResFin p A] [IsLocalRing R] [IsArtinianRing R] [Nontrivial R'] (h : IsThickeningDatum A π f t κ)
include h

theorem sml {x y} (e : π x = f y) (m : y ∈ maximalIdeal _) : IsMaximalModNilpotent A x := by
  obtain ⟨a, m, k⟩ := exists_pre p h.range 1 (y := y) (by rwa [pow_one])
  exact ⟨a, (pow_one (maximalIdeal A)).le m, Ring.KrullDimLE.isNilpotent_iff_mem_maximalIdeal.2 fun u => (u.map π).ne_zero (by rw [map_sub, e, ← k]; exact sub_self _)⟩

theorem reduces {x} (X : IsNat v x) {c} (C : IsCarryHom b v A t κ c) {N : Set (Dec v)} (G : Gen N) (e : ∀ g ∈ N, (c g).map π = (x g).map f) :
    ∀ g ∈ Dec v, (c g).map π = (x g).map f := by
  refine fun g m => G _ ?_ (by simp [C.one, X.one]) (fun g k a c' => ?_) e ⟨g, m⟩
  · let _ := (π.comp (algebraMap A R)).toAlgebra
    simp only [eq_iff_elementCoord_eq, cd_map_apply, Set.setOf_forall]
    refine isClosed_iInter fun i => IsCont.isClosed_eq (A := A) ?_ (isCont_of_range p h.range (X.cont i))
    exact IsCont.map (h := fun g : Dec v => cd (c g) i) (by cases i; exacts [C.cont_y _ _, C.cont_e _]) (AlgHom.mk π fun _ => rfl : R →ₐ[A] R').toLinearMap
  have e₁ := congrArg (El.map π) (C.mul g g.2 k k.2)
  have ht : π ∘ t = f ∘ (universalLift n b S).t := h.ht
  have e₂ : (b.carry t κ g k).map π = (b.carry (universalLift n b S).t (kappa (universalLift n b S).t (universalLift n b S).x) g k).map f := by
    rw [b.map_carry, b.map_carry, ht]
    exact congrArg _ (congrArg _ (List.map_congr_left fun w m => congrArg _ ((h.hκ w (Finset.mem_filter.1 (Finset.mem_toList.1 m)).1).2.trans (map_kappa f _ w).symm)))
  obtain ⟨d, i⟩ := central_inv (t := (universalLift n b S).t) (fun j a => isUnit_one_sub_self_of_mem_nonunits _ (mul_mem_nonunits_left (universalLift_t_mem_maximalIdeal b S j)))
    (b.carry_y (t := (universalLift n b S).t) (g := g) (h := k) fun w _ => (isLocLift_universalLift n b S).1.kappa_y w)
  rw [map_groupMul, map_groupMul, a, c', e₂, ht, ← map_groupMul _ f, ← X.mul g g.2 k k.2] at e₁
  simpa only [groupMul_assoc, ← map_groupMul, i, El.map_one, groupMul_one, Subgroup.coe_mul] using congrArg (groupLaw₂ (f ∘ (universalLift n b S).t) · (d.map f)) e₁

theorem model {x} (X : IsNat v x) {ι : Type} [Finite ι] (γ : ι → El n R) (g : ι → F.G) (e : ∀ i, (γ i).map π = (x (g i)).map f) :
    ∃ (M : Type) (_ : Monoid M) (_ : TopologicalSpace M) (_ : T2Space M) (_ : ContinuousMul M) (_ : ZPow p M) (j : M →* TriangularMonoid t) (Γ : ι → M) (K : b.null → M),
      Injective j ∧ (∀ i, j (Γ i) = TriangularMonoid.of t (γ i)) ∧ (∀ w, j (K w) = TriangularMonoid.of t (κ w)) ∧ (∀ w g, Commute g (K w)) ∧
      ∀ c : Dec v → M, Continuous c → c 1 = 1 → (∀ g k, j (c (g * k)) * TriangularMonoid.of t (b.carry t κ g k) = j (c g * c k)) →
        ∃ d, IsCarryHom b v A t κ d ∧ ∀ g : Dec v, TriangularMonoid.of t (d g) = j (c g) := by
  have sm {c : El n R} {y : El n (𝒴 n b S)} (e : c.map π = y.map f) (r : y.map (Ideal.Quotient.mk (maximalIdeal _)) = 1) (i) : IsMaximalModNilpotent A (cd c i - cd 1 i) :=
    h.sml (y := cd y i - cd 1 i) (by rw [map_sub, map_sub, map_elementCoord_one, map_elementCoord_one, ← cd_map_apply π, e, cd_map_apply]) (map_eq_iff.1 (r.trans (El.map_one _).symm) i)
  have st (j) : IsMaximalModNilpotent A (t j) := h.sml (x := t j) (y := (universalLift n b S).t j) (congrFun h.ht j) (universalLift_t_mem_maximalIdeal b S j)
  have sk (w : b.null) := sm (c := κ w) (y := kappa (universalLift n b S).t (universalLift n b S).x w) (by rw [(h.hκ w w.2).2, map_kappa, pt])
    (by rw [kappa, map_groupMul, universalLift_map_residue_eq_one, universalLift_map_residue_eq_one, groupMul_one])
  obtain ⟨M, _, i₁, i₂, i₃, i₄, j, inj, ex, ct⟩ := exists_model (A := A) (p := p) (Dec v) (ResFin.p_mem p A) st (Sum.elim γ fun w : b.null => κ w)
    (Sum.forall.2 ⟨fun i => sm (e i) (X.res _), sk⟩)
  choose Γ k using ex
  refine ⟨M, _, i₁, i₂, i₃, i₄, j, (Γ <| .inl ·), (Γ <| .inr ·), inj, fun _ => k _, fun _ => k _, fun w g => .of_map inj (by rw [k]; exact central (h.hκ w w.2).1 _), fun c cc o m => ?_⟩
  obtain ⟨d, e⟩ : ∃ d : F.G → El n R, ∀ g : Dec v, TriangularMonoid.of t (d g) = j (c g) :=
    ⟨extend Subtype.val (fun g => (TriangularMonoid.of t).symm (j (c g))) 1, fun g => by rw [Subtype.val_injective.extend_apply]; rfl⟩
  have ct := ct c cc
  simp only [map_mul, ← e] at m ct
  exact ⟨d, ⟨(e 1).trans ((congrArg j o).trans j.map_one), fun g a k c => m ⟨g, a⟩ ⟨k, c⟩, fun i k => ct (.inl (i, k)), fun j => ct (.inr j)⟩, e⟩

theorem lift_basis {x} (X : IsNat v x) {m} {N} {g : Fin m → Dec v} (B : IsBasis N g) (rN : ∀ w ∈ b.null, ∀ g ∈ N, b.r w g = 0) (xN : ∀ g ∈ N, x g = 1)
    (γ : Fin m → El n R) (red : ∀ i, (γ i).map π = (x (g i)).map f) (comm : ∀ i k, Commute (TriangularMonoid.of t (γ i)) (TriangularMonoid.of t (γ k))) :
    ∃ c, IsCarryHom b v A t κ c ∧ (∀ g ∈ Dec v, (c g).map π = (x g).map f) ∧ (∀ i, c (g i) = γ i) ∧ ∀ g ∈ N, c g = 1 := by
  obtain ⟨M, _, _, _, _, _, j, Γ, K, inj, jΓ, jK, cen, mk⟩ := h.model X γ _ red
  choose l lN lg using B.dual
  have cl (i) : Continuous fun g => (l i g).toAdd := continuous_toAdd.comp (l i).continuous
  have ex (w : b.null) : ∃ s : Dec v → ℤ_[p], Continuous s ∧ (∀ x ∈ insert 1 (N ∪ .range g), s x = 0) ∧
      ∀ x y, s x + s y = s (x * y) + if Δ w.1 ≤ b.r w x + b.r w y then 1 else 0 := by
    have n := Δ_ne (b.shallow w (b.null_le w.2)).1 (b.shallow w (b.null_le w.2)).2
    let u (x : Dec v) : ℤ_[p] := b.r w x - ∑ i, b.r w (g i) * (l i x).toAdd
    have cu : Continuous u := .sub (((b.r_cont w w.2).comp (Nat.cast : ℕ → ℤ_[p])).continuous.comp continuous_subtype_val) (continuous_finset_sum _ fun i _ => (cl i).const_mul _)
    have mu (x y) : u (x * y) = u x + u y - Δ w.1 * if Δ w.1 ≤ b.r w x + b.r w y then 1 else 0 := by
      simp only [u, Subgroup.coe_mul, r_add w.2, map_mul, toAdd_mul, mul_add, Finset.sum_add_distrib]; ring
    have z : ∀ x ∈ insert 1 (N ∪ .range g), u x = 0 := by
      rintro x (rfl | m | ⟨i, rfl⟩)
      exacts [by simp [u, r_one w.2], by simp [u, rN w w.2 x m, lN _ x m], by simp [u, lg]]
    obtain ⟨s, cs, e⟩ := exists_div n cu <| B.gen _ (isClosed_dvd _ cu) (z 1 (.inl rfl) ▸ dvd_zero _)
      (fun x y a c => mu x y ▸ (a.add c).sub (dvd_mul_right ..)) fun x m => z x (.inr m) ▸ dvd_zero _
    exact ⟨s, cs, fun x m => mul_left_cancel₀ n (by rw [← e, z x m, mul_zero]), fun x y => mul_left_cancel₀ n (by simp only [mul_add, ← e, mu]; ring)⟩
  choose s cs s0 ms using ex
  obtain ⟨e, ce, e1⟩ := exists_multi (p := p) (Sum.elim Γ K) (by
    rintro (i | w) (k | w')
    exacts [.of_map inj (by simpa only [Sum.elim_inl, jΓ] using comm i k), cen .., (cen ..).symm, cen ..])
  let V (x) := Sum.elim (fun i => (l i x).toAdd) (s · x)
  have V0 (x) (m : x ∈ insert 1 N) : e (V x) = 1 := (congrArg e (funext (Sum.forall.2 ⟨fun i => show l i x = 1 from m.elim (· ▸ map_one _) (lN i x),
    fun w => s0 w x (m.imp_right .inl)⟩) : V x = 0)).trans e.map_zero_eq_one
  have V1 (i) : V (g i) = Pi.single (.inl i) 1 := by ext (k | w) <;> simp [V, lg, Pi.single_apply, s0 _ _ (.inr (.inr ⟨i, rfl⟩))]
  let δ (w : F.Prime) : Fin m ⊕ b.null → ℤ_[p] := Sum.elim 0 fun u => if u.1 = w then 1 else 0
  have car (L : List F.Prime) (m : ∀ w ∈ L, w ∈ b.null) : (L.map fun w => TriangularMonoid.of t (κ w)).prod = j (e (L.map δ).sum) := by
    induction L with
    | nil => simp
    | cons w L ih =>
      rw [List.forall_mem_cons] at m
      have : δ w = Pi.single (.inr ⟨w, m.1⟩) 1 := by ext (k | ⟨u, _⟩) <;> simp [δ, Pi.single_apply]
      simp [e.map_add_eq_mul, ih m.2, this, e1, jK]
  obtain ⟨c, C, k⟩ := mk (fun x => e (V x)) (ce.comp (continuous_pi (Sum.forall.2 ⟨cl, cs⟩))) (V0 1 (.inl rfl)) fun x y => by
    rw [Base.carry, Equiv.apply_symm_apply, car _ fun w m => (Finset.mem_filter.1 (Finset.mem_toList.1 m)).1, ← map_mul, ← e.map_add_eq_mul, ← e.map_add_eq_mul, Finset.sum_map_toList]
    congr 2; ext (i | w) <;> simp [V, δ, ms, Finset.sum_apply]
  have cg (i) : c (g i) = γ i := (TriangularMonoid.of t).injective (by rw [k, V1, e1]; exact jΓ i)
  have cN (x) (m : x ∈ N) : c x = 1 := (TriangularMonoid.of t).injective (by rw [k, V0 x (.inr m)]; exact j.map_one)
  refine ⟨c, C, h.reduces X C B.gen ?_, cg, cN⟩
  rintro y (m | ⟨i, rfl⟩)
  exacts [by rw [cN y m, xN y m, El.map_one, El.map_one], by rw [cg, red]]

theorem lift_tame (m : v ∈ b.ram) {φ : F.G} (fr : v.place.IsFrob F.G φ) {Φ X Z} (T : IsTame b t v φ Φ X Z)
    (k : v ∈ b.null → TriangularMonoid.of t X ^ Δ v = TriangularMonoid.of t Z * TriangularMonoid.of t (κ v)) (red : Φ.map π = (pt f).x φ ∧ X.map π = (pt f).x (tau v) ∧ Z.map π = (pt f).x (sigma v)) :
    ∃ c, IsCarryHom b v A t κ c ∧ (∀ g ∈ Dec v, (c g).map π = (pt f).x g) ∧ c φ = Φ ∧ c (tau v) = X ∧ c (sigma v) = Z := by
  obtain ⟨w, d⟩ := b.shallow v m
  have ne := Δ_ne w d
  obtain ⟨φ, rfl⟩ : ∃ ψ : Dec v, ψ.1 = φ := ⟨⟨φ, fr.mem_D⟩, rfl⟩
  obtain ⟨M, _, _, _, _, _, j, Γ, K, inj, jΓ, jK, cen, mk⟩ := h.model (nat_x n b S v) ![Φ, X, Z] ![φ, tau v, sigma v] fun i => by fin_cases i; exacts [red.1, red.2.1, red.2.2]
  obtain ⟨e, a, u, C, eφ, af, ine⟩ := exists_coords w d fr
  have a0 {g} (i : g ∈ InertiaInDecomposition₂ v) (z : tm g = 0) : a g = 0 := (ine g i).2 0 (by rw [z, zero_mul])
  have aτ := (ine _ (tau_in w)).2 1 (one_mul _).symm
  have aσ := (ine _ (pow_mem (tau_in w) _)).2 _ (tameCocycle_pow_of_mem_inertia w (tau_in w) (Δ v))
  obtain ⟨K, s, cen, cs, pow, car, s0, sτ, sσ⟩ : ∃ (K : M) (s : Dec v → ℤ_[p]), (∀ g, Commute g K) ∧ Continuous s ∧ Γ 1 ^ Δ v = Γ 2 * K ∧
      (∀ x y, j (pw K (s x + s y - s (x * y) - e x * a y)) = TriangularMonoid.of t (b.carry t κ x y)) ∧ (∀ g ∈ InertiaInDecomposition₂ v, tm g = 0 → s g = 0) ∧ s (decompositionTameGenerator w) = 0 ∧ pw K (1 + s (decompositionTameGenerator w ^ Δ v)) = 1 := by
    by_cases o : v ∈ b.null; swap
    · exact ⟨1, 0, .one_right, continuous_const, inj (by rw [mul_one, map_pow, jΓ, jΓ]; exact (T.pow o).symm), fun x y => by simp [b.carry_ram m x.2 y.2, o], by simp⟩
    have cu : Continuous fun x : Dec v => b.r v x - a x := .sub (((b.r_cont v o).comp (Nat.cast : ℕ → ℤ_[p])).continuous.comp continuous_subtype_val) C.ca
    have z (g) (i : g ∈ InertiaInDecomposition₂ v) (z : tm g = 0) : b.r v g - a g = 0 := by simp [a0 i z, b.mem_ker.1 (tame_ker f w i z).1 v o]
    have mu (x y : Dec v) : b.r v (x * y).1 - a (x * y) = (b.r v x - a x) + (b.r v y - a y) - Δ v * (e x * a y + if Δ v ≤ b.r v x + b.r v y then 1 else 0) := by
      rw [Subgroup.coe_mul, r_add o, C.ma]; ring
    obtain ⟨s, cs, hs⟩ := exists_div ne cu <| gen_tame (φ := decompositionFrobenius v) w (isFrob_frob v) _ (isClosed_dvd _ cu) (by rw [z 1 (one_mem _) tameCocycle_one]; exact dvd_zero _)
      (fun x y a c => mu x y ▸ (a.add c).sub (dvd_mul_right ..)) (by
        rintro g (rfl | rfl | i)
        exacts [by simp [af, b.r_self v o], by simp [aτ, b.r_self v o], by simp [z g i.1 i.2]])
    refine ⟨K ⟨v, o⟩, s, cen _, cs, inj (by rw [map_mul, map_pow, jΓ, jΓ, jK]; exact k o), fun x y => ?_, fun g i e => mul_left_cancel₀ ne (by rw [← hs, z g i e, mul_zero]),
      mul_left_cancel₀ ne (by rw [← hs]; simp [aτ, b.r_self v o]), (congrArg _ (mul_left_cancel₀ ne ?_)).trans (padicPow_zero₃ (p := p) _)⟩
    · have := mu x y
      simp only [hs] at this
      rw [show s x + s y - s (x * y) - e x * a y = if Δ v ≤ b.r v x + b.r v y then 1 else 0 from mul_left_cancel₀ ne (by linear_combination -this), b.carry_ram m x.2 y.2]
      by_cases l : Δ v ≤ b.r v x + b.r v y <;> simp [l, o, jK]
    · rw [mul_add, ← hs, aσ, show b.r v (decompositionTameGenerator w ^ Δ v).1 = 0 from b.mem_ker.1 (sigma_ker m) v o]; simp
  obtain ⟨N, q, ord, dvd, rel⟩ := T.rel
  obtain ⟨c₀, cc, mul, cφ, val⟩ := C.exists_hom cs (Φ := Γ 0) cen pow (N := p ^ N) (m := q) (inj (by rw [map_pow, jΓ, map_one]; exact ord))
    (by rw [← mul_dvd_mul_iff_left ne, mul_sub, ← eφ, Nat.cast_pow]; exact dvd) (inj (by simp only [map_mul, map_pow, jΓ]; exact rel))
  have c0 {g} (i : g ∈ InertiaInDecomposition₂ v) (z : tm g = 0) : c₀ g = 1 := by simp [val g (ine g i).1, a0 i z, s0 g i z]
  obtain ⟨c, H, hc⟩ := mk c₀ cc (c0 (one_mem _) tameCocycle_one) fun x y => by rw [← mul, map_mul, car]
  have e₁ : c φ = Φ := (TriangularMonoid.of t).injective (by rw [hc, cφ, jΓ]; rfl)
  have e₂ : c (tau v) = X := (TriangularMonoid.of t).injective ((hc (decompositionTameGenerator w)).trans (by simp [val _ (ine _ (tau_in w)).1, aτ, sτ, jΓ]))
  refine ⟨c, H, h.reduces (nat_x n b S v) H (gen_tame w fr) ?_, e₁, e₂, (TriangularMonoid.of t).injective ((hc (decompositionTameGenerator w ^ Δ v)).trans ?_)⟩
  · rintro g (rfl | rfl | i)
    · exact e₁ ▸ red.1
    · exact (congrArg _ e₂).trans red.2.1
    · rw [show c g = 1 from (TriangularMonoid.of t).injective (by simp [hc, c0 i.1 i.2]), El.map_one]; exact (tame_ker f w i.1 i.2).2.symm
  · rw [padicPow_add₄, padicPow_one₄] at sσ
    rw [val _ (ine _ (pow_mem (tau_in w) _)).1, aσ, padicPow_natCast₅, pow, mul_assoc, sσ, mul_one, jΓ]; rfl

end IsThickeningDatum
end ArtinAllFields.GaloisLifts.LiftingRing.LocalLifts
