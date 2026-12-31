import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.ObstructionVanishing.TwistedRing
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.ObstructionVanishing.DerivationOfLift
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.BasePointObstruction
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.Gal ArtinSoluble ArtinSoluble.CA Filter IsLocalRing

section TwCNL
variable {C : Type} [CommRing C]

theorem mem_squareZeroSubring_iff {N : Ideal C} {x : DualNumber C} : x ∈ sqz N ↔ x.snd ∈ N := Iff.rfl

theorem ne_top_of_sq {N : Ideal C} [Nontrivial C] (hN : N * N = ⊥) : N ≠ ⊤ := fun h => by
  have h1 : (1 : C) ∈ N := by rw [h]; trivial
  have : (1 : C) * 1 ∈ N * N := Ideal.mul_mem_mul h1 h1
  rw [hN, one_mul, Ideal.mem_bot] at this; exact one_ne_zero this

theorem isUnit_squareZeroSubring_iff {N : Ideal C} (x : sqz N) : IsUnit x ↔ IsUnit (x : DualNumber C).fst := by
  constructor
  · intro h
    exact h.map ((TrivSqZeroExt.fstHom C C C).toRingHom.comp (sqz N).val.toRingHom)
  · rintro ⟨u, hu⟩
    let y : DualNumber C := TrivSqZeroExt.inl (↑u⁻¹ : C) - TrivSqZeroExt.inr ((↑u⁻¹ : C) * ↑u⁻¹ * (x : DualNumber C).snd)
    have hy : y ∈ sqz N := by
      show y.snd ∈ N
      simp only [y, TrivSqZeroExt.snd_sub, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_sub]
      exact N.neg_mem (N.mul_mem_left _ x.2)
    have key : x * ⟨y, hy⟩ = 1 := Subtype.ext (by
    have hx : (x : DualNumber C) = TrivSqZeroExt.inl (x : DualNumber C).fst + TrivSqZeroExt.inr (x : DualNumber C).snd :=
      (TrivSqZeroExt.inl_fst_add_inr_snd_eq _).symm
    show (x : DualNumber C) * y = 1
    rw [hx]; ext
    · simp [y, ← hu]
    · simp [y, ← hu, smul_eq_mul]
      linear_combination (-((↑u⁻¹ : C) * TrivSqZeroExt.snd (x : DualNumber C))) * u.mul_inv)
    exact ⟨⟨x, ⟨y, hy⟩, key, by rw [mul_comm]; exact key⟩, rfl⟩

variable [IsLocalRing C]

instance isLocalRing_squareZeroSubring (N : Ideal C) : IsLocalRing (sqz N) :=
  .of_isUnit_or_isUnit_one_sub_self fun x => by
    rw [isUnit_squareZeroSubring_iff, isUnit_squareZeroSubring_iff]
    simpa using IsLocalRing.isUnit_or_isUnit_one_sub_self (x : DualNumber C).fst

theorem mem_maximalIdeal_squareZeroSubring {N : Ideal C} (x : sqz N) : x ∈ maximalIdeal (sqz N) ↔ (x : DualNumber C).fst ∈ maximalIdeal C := by
  rw [mem_maximalIdeal, mem_nonunits_iff, isUnit_squareZeroSubring_iff, ← mem_nonunits_iff, ← mem_maximalIdeal]
end TwCNL

section SquareZeroCompleteLocal₂
variable {C : Type} [CommRing C] [IsCNL C] (N : Ideal C)

instance isNoetherian_squareZeroSubring : IsNoetherian C (sqz N) :=
  have : IsNoetherian C (DualNumber C) := inferInstanceAs (IsNoetherian C (C × C))
  isNoetherian_submodule' (Subalgebra.toSubmodule (sqz N))

instance finite_squareZeroSubring : Module.Finite C (sqz N) := inferInstance

instance isNoetherianRing_squareZeroSubring : IsNoetherianRing (sqz N) := isNoetherian_of_tower C inferInstance

theorem isAdicComplete_squareZeroSubring : IsAdicComplete (maximalIdeal C) (sqz N) := isAdicComplete_of_finite _

abbrev squareZeroExtendedMaxIdeal : Ideal (sqz N) := (maximalIdeal C).map (algebraMap C (sqz N))

theorem squareZeroMaxIdeal_pow_smul_top_eq (k : ℕ) : ((squareZeroExtendedMaxIdeal N ^ k • ⊤ : Submodule (sqz N) (sqz N)) : Set (sqz N)) =
    ((maximalIdeal C ^ k • ⊤ : Submodule C (sqz N)) : Set (sqz N)) := by
  rw [squareZeroExtendedMaxIdeal, ← Ideal.map_pow, Ideal.smul_top_eq_map (maximalIdeal C ^ k), smul_eq_mul, Ideal.mul_top]
  rfl

theorem complete_J : IsAdicComplete (squareZeroExtendedMaxIdeal N) (sqz N) := by
  have h := isAdicComplete_squareZeroSubring N
  have e : ∀ k (x y : sqz N), x ≡ y [SMOD (squareZeroExtendedMaxIdeal N ^ k • ⊤ : Submodule (sqz N) (sqz N))] ↔
      x ≡ y [SMOD (maximalIdeal C ^ k • ⊤ : Submodule C (sqz N))] := fun k x y => by
    rw [SModEq.sub_mem, SModEq.sub_mem, ← SetLike.mem_coe, squareZeroMaxIdeal_pow_smul_top_eq, SetLike.mem_coe]
  refine { haus' := fun x hx => h.haus' x fun k => (e k x 0).1 (hx k), prec' := fun f hf => ?_ }
  obtain ⟨L, hL⟩ := h.prec' f fun {m n} hmn => (e m _ _).1 (hf hmn)
  exact ⟨L, fun k => (e k _ _).2 (hL k)⟩

variable {N} in
theorem N_le_max (hN : N * N = ⊥) : N ≤ maximalIdeal C := le_maximalIdeal (ne_top_of_sq hN)

theorem max_sq : maximalIdeal (sqz N) ^ 2 ≤ squareZeroExtendedMaxIdeal N := by
  rw [sq, Ideal.mul_le]
  intro x hx y hy
  rw [mem_maximalIdeal_squareZeroSubring] at hx hy
  have e : x * y = algebraMap C (sqz N) (x : DualNumber C).fst * y +
      algebraMap C (sqz N) (y : DualNumber C).fst * ⟨TrivSqZeroExt.inr (x : DualNumber C).snd, by
        show TrivSqZeroExt.snd (TrivSqZeroExt.inr ((x : DualNumber C).snd) : DualNumber C) ∈ N
        rw [TrivSqZeroExt.snd_inr]; exact x.2⟩ :=
    Subtype.ext (by
      ext
      · simp [TrivSqZeroExt.algebraMap_eq_inl]
      · simp [TrivSqZeroExt.algebraMap_eq_inl, smul_eq_mul])
  rw [e]
  exact add_mem (Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hx)) (Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hy))

theorem squareZeroExtendedMaxIdeal_le : squareZeroExtendedMaxIdeal N ^ 1 ≤ maximalIdeal (sqz N) := by
  rw [pow_one, squareZeroExtendedMaxIdeal, Ideal.map_le_iff_le_comap]
  intro c hc
  rw [Ideal.mem_comap, mem_maximalIdeal_squareZeroSubring]
  simpa [Subalgebra.algebraMap_eq, TrivSqZeroExt.algebraMap_eq_inl] using hc

instance isAdicComplete_squareZero : IsAdicComplete (maximalIdeal (sqz N)) (sqz N) :=
  have := complete_J N
  isAdicComplete_of_pow_le (squareZeroExtendedMaxIdeal_le N) (max_sq N)

instance squareZero_isCompleteNoetherianLocal : IsCNL (sqz N) := {}

theorem twist_le_max (l : C) (hN : N * N = ⊥) : twist N l ≤ maximalIdeal (sqz N) := by
  rw [twist, Ideal.span_le]
  rintro x ⟨m, hm, e⟩
  rw [SetLike.mem_coe, mem_maximalIdeal_squareZeroSubring, e]
  simpa using N_le_max hN hm

theorem isCompleteNoetherianLocal_twist (l : C) (hN : N * N = ⊥) : IsCNL (TwistedSquareZeroRing N l) :=
  have : Nontrivial (TwistedSquareZeroRing N l) := Ideal.Quotient.nontrivial_iff.2 (ne_top_of_le_ne_top (maximalIdeal.isMaximal _).ne_top (twist_le_max N l hN))
  isCNL_of_surjective_of_nontrivial (Ideal.Quotient.mk (twist N l)) Ideal.Quotient.mk_surjective
end SquareZeroCompleteLocal₂

section Kap
variable {C : Type} [CommRing C] (N : Ideal C) (l : C)

def kap (x : sqz N) : C := l * (x : DualNumber C).fst + (x : DualNumber C).snd

theorem kap_add (x y : sqz N) : kap N l (x + y) = kap N l x + kap N l y := by simp [kap]; ring
theorem kap_sub (x y : sqz N) : kap N l (x - y) = kap N l x - kap N l y := by simp [kap]; ring
theorem kap_zero : kap N l 0 = 0 := by simp [kap]
theorem kap_alg (c : C) (x : sqz N) : kap N l (algebraMap C (sqz N) c * x) = c * kap N l x := by
  simp [kap, TrivSqZeroExt.algebraMap_eq_inl, smul_eq_mul]; ring

variable {N} in
theorem twist_shape (hN : N * N = ⊥) {t : sqz N} (ht : t ∈ twist N l) :
    (t : DualNumber C).fst ∈ N ∧ (t : DualNumber C).snd = -(l * (t : DualNumber C).fst) := by
  refine Submodule.span_induction (p := fun (t : sqz N) _ => (t : DualNumber C).fst ∈ N ∧ (t : DualNumber C).snd = -(l * (t : DualNumber C).fst))
    ?_ ?_ ?_ ?_ ht
  · rintro x ⟨m, hm, e⟩; rw [e]; simpa using hm
  · simp
  · rintro x y - - ⟨hx, ex⟩ ⟨hy, ey⟩
    refine ⟨by simpa using N.add_mem hx hy, ?_⟩
    simp only [Subalgebra.coe_add, TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, ex, ey]; ring
  · rintro s x - ⟨hx, ex⟩
    have hb : (s : DualNumber C).snd * (x : DualNumber C).fst = 0 := by
      have := Ideal.mul_mem_mul s.2 hx
      rwa [hN, Ideal.mem_bot] at this
    refine ⟨by simpa using N.mul_mem_left (s : DualNumber C).fst hx, ?_⟩
    simp only [smul_eq_mul, Subalgebra.coe_mul, TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, ex, smul_eq_mul,
      MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
    linear_combination hb

theorem kap_twist (hN : N * N = ⊥) {t : sqz N} (ht : t ∈ twist N l) : kap N l t = 0 := by
  obtain ⟨-, e⟩ := twist_shape l hN ht
  simp [kap, e]

def kbar (x : TwistedSquareZeroRing N l) : C := kap N l (Quotient.out x)

theorem kbar_mk (hN : N * N = ⊥) (x : sqz N) : kbar N l (Ideal.Quotient.mk (twist N l) x) = kap N l x := by
  have e : Ideal.Quotient.mk (twist N l) (Quotient.out (Ideal.Quotient.mk (twist N l) x)) = Ideal.Quotient.mk (twist N l) x :=
    Quotient.out_eq _
  rw [Ideal.Quotient.eq] at e
  have := kap_twist N l hN e
  rw [kap_sub, sub_eq_zero] at this
  exact this
end Kap

section TwKer
variable {C : Type} [CommRing C] {N : Ideal C} {l : C}

theorem twKer_mem {x : TwistedSquareZeroRing N l} : x ∈ twKer N l ↔ ∃ k : sqz N, (k : DualNumber C).fst ∈ N ∧ Ideal.Quotient.mk _ k = x := by
  rw [twKer, Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective]
  simp [RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem]

theorem twKer_mul (hN : N * N = ⊥) {x y : TwistedSquareZeroRing N l} (hx : x ∈ twKer N l) (hy : y ∈ twKer N l) : x * y = 0 := by
  obtain ⟨a, ha, rfl⟩ := twKer_mem.1 hx
  obtain ⟨b, hb, rfl⟩ := twKer_mem.1 hy
  have z : ∀ u v : C, u ∈ N → v ∈ N → u * v = 0 := fun u v hu hv => by
    have := Ideal.mul_mem_mul hu hv; rwa [hN, Ideal.mem_bot] at this
  rw [← map_mul]
  convert map_zero (Ideal.Quotient.mk (twist N l))
  refine Subtype.ext ?_
  ext
  · simp [z _ _ ha hb]
  · simp [smul_eq_mul, z _ _ ha b.2]; rw [mul_comm]; exact z _ _ hb a.2

theorem kbar_add (hN : N * N = ⊥) (x y : TwistedSquareZeroRing N l) : kbar N l (x + y) = kbar N l x + kbar N l y := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [← map_add, kbar_mk N l hN, kbar_mk N l hN, kbar_mk N l hN, kap_add]

theorem kbar_sub (hN : N * N = ⊥) (x y : TwistedSquareZeroRing N l) : kbar N l (x - y) = kbar N l x - kbar N l y := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [← map_sub, kbar_mk N l hN, kbar_mk N l hN, kbar_mk N l hN, kap_sub]

theorem ιT_apply (c : C) : ιT N l c = Ideal.Quotient.mk (twist N l) (algebraMap C (sqz N) c) := rfl

theorem kbar_ι_mul (hN : N * N = ⊥) (c : C) (x : TwistedSquareZeroRing N l) : kbar N l (ιT N l c * x) = c * kbar N l x := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [ιT_apply, ← map_mul, kbar_mk N l hN, kbar_mk N l hN, kap_alg]

theorem kbar_ι (hN : N * N = ⊥) (c : C) : kbar N l (ιT N l c) = l * c := by
  rw [ιT_apply, kbar_mk N l hN]; simp [kap, TrivSqZeroExt.algebraMap_eq_inl]

theorem kbar_mem (hN : N * N = ⊥) {x : TwistedSquareZeroRing N l} (hx : x ∈ twKer N l) : kbar N l x ∈ N := by
  obtain ⟨a, ha, rfl⟩ := twKer_mem.1 hx
  rw [kbar_mk N l hN]
  exact N.add_mem (N.mul_mem_left _ ha) a.2

variable [IsCNL C]

theorem tw_max_of [IsLocalRing (TwistedSquareZeroRing N l)] (hN : N * N = ⊥) {a : sqz N} (ha : a ∈ maximalIdeal (sqz N)) :
    Ideal.Quotient.mk (twist N l) a ∈ maximalIdeal (TwistedSquareZeroRing N l) := by
  rw [mem_maximalIdeal, mem_nonunits_iff]
  rintro ⟨u, hu⟩
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (↑u⁻¹ : TwistedSquareZeroRing N l)
  have e : Ideal.Quotient.mk (twist N l) (a * b) = Ideal.Quotient.mk (twist N l) 1 := by
    rw [map_mul, hb, ← hu, map_one, Units.mul_inv]
  rw [Ideal.Quotient.eq] at e
  have h1 := twist_le_max N l hN e
  have h2 : a * b ∈ maximalIdeal (sqz N) := Ideal.mul_mem_right _ _ ha
  exact (maximalIdeal.isMaximal (sqz N)).ne_top ((Ideal.eq_top_iff_one _).2 (by simpa using sub_mem h2 h1))

theorem twKer_le_max [IsLocalRing (TwistedSquareZeroRing N l)] (hN : N * N = ⊥) : twKer N l ≤ maximalIdeal (TwistedSquareZeroRing N l) := by
  intro x hx
  obtain ⟨a, ha, rfl⟩ := twKer_mem.1 hx
  exact tw_max_of hN ((mem_maximalIdeal_squareZeroSubring a).2 (N_le_max hN ha))

end TwKer

variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n : ℕ} {𝔶 : Ideal (𝒰 O D.K n)}

theorem delta_of_twisted' (S : D.K.Lev) (lam : 𝒰 O D.K n) (C : Type) [CommRing C] [Algebra O C] [IsCNL C] (N : Ideal C)
    (g : 𝒰 O D.K n →ₐ[O] C) [IsLocalHom g] (hN : N * N = ⊥) (h𝔶 : ∀ y ∈ 𝔶, ∀ z ∈ N, g y * z = 0)
    (hI : ∀ r ∈ sols O n S, g r ∈ N) (hl : ∀ c ∈ locs O D.K n, g (toLoc O D.K n c) = 0)
    (P : Sol D.K n (TwistedSquareZeroRing N (g lam))) (hP : IsSol S P)
    (hloc : ∀ a, P.co (.loc a) = ιT N (g lam) (g (Ser.X O (SCo.loc a))))
    (hker : ∀ a, P.co a - ιT N (g lam) (g (Ser.X O a)) ∈ twKer N (g lam)) :
    ∃ δ : 𝒰 O D.K n →ₗ[O] C, (∀ a b, δ (a * b) = g a * δ b + g b * δ a) ∧ (∀ u, δ u ∈ N) ∧
      (∀ a, δ (toLoc O D.K n a) = 0) ∧ ∀ r ∈ sols O n S, δ r = g lam * g r := by
  classical
  have hcnl : IsCNL (TwistedSquareZeroRing N (g lam)) := isCompleteNoetherianLocal_twist N (g lam) hN
  have hlr : IsLocalRing (TwistedSquareZeroRing N (g lam)) := hcnl.isLocalRing
  have hO : IsLocalHom (algebraMap O (𝒰 O D.K n)) := AnalyticLocalRing.loc
  have : IsLocalHom (algebraMap O C) := ⟨fun o ho => by
    rw [← g.commutes] at ho
    exact isUnit_of_map_unit (algebraMap O (𝒰 O D.K n)) o (isUnit_of_map_unit g _ ho)⟩
  have hι : IsLocalHom (ιT N (g lam)) := ⟨fun c hc => by
    by_contra h
    have hm : c ∈ maximalIdeal C := (mem_maximalIdeal _).2 h
    refine (mem_maximalIdeal _).1 (tw_max_of (l := g lam) hN ((mem_maximalIdeal_squareZeroSubring _).2 ?_)) hc
    exact hm⟩
  have : IsLocalHom (algebraMap O (TwistedSquareZeroRing N (g lam))) := ⟨fun o ho =>
    isUnit_of_map_unit (algebraMap O C) o (isUnit_of_map_unit (ιT N (g lam)) _ ho)⟩
  have : AnalyticLocalRing O (TwistedSquareZeroRing N (g lam)) := AnalyticLocalRing.of_isCNL
  let f₂ : 𝒰 O D.K n →ₐ[O] TwistedSquareZeroRing N (g lam) :=
    { (ιT N (g lam)).comp g.toRingHom with commutes' := fun o => by simp; rfl }
  have hf₂ : ∀ u, f₂ u = ιT N (g lam) (g u) := fun _ => rfl
  have : IsLocalHom f₂ := ⟨fun a ha => isUnit_of_map_unit g a (isUnit_of_map_unit (ιT N (g lam)) _ ha)⟩
  have hmem : ∀ a, P.co a ∈ maximalIdeal (TwistedSquareZeroRing N (g lam)) := fun a => by
    have h1 : f₂ (Ser.X O a) ∈ maximalIdeal (TwistedSquareZeroRing N (g lam)) :=
      (mem_maximalIdeal _).2 fun hu => (mem_maximalIdeal _).1 (Ser.X_mem a) (isUnit_of_map_unit f₂ _ hu)
    have h2 := twKer_le_max hN (hker a)
    have := add_mem h2 h1
    rwa [hf₂, sub_add_cancel] at this
  let f₁ := Sol.hom O P
  have hf₁X : ∀ a, f₁ (Ser.X O a) = P.co a := Ser.ev_X hmem
  have : IsLocalHom f₁ := (Ser.isLocalHom_iff f₁).2 fun i => by rw [hf₁X]; exact hmem i
  have hsol : ∀ r ∈ sols O n S, f₁ r = 0 := fun r hr =>
    (sols_le_ker f₁).2 (by rw [Sol.map_hom hmem]; exact hP) hr
  have hD : ∀ u, f₂ u - f₁ u ∈ twKer N (g lam) := Ser.sub_mem f₂ f₁ fun i => by
    rw [hf₁X, hf₂, ← neg_sub]; exact (twKer N (g lam)).neg_mem (hker i)
  have : IsLocalHom (f₁.comp (toLoc O D.K n)) :=
    ⟨fun a ha => isUnit_of_map_unit (toLoc O D.K n) a (isUnit_of_map_unit f₁ _ ha)⟩
  have hloc' : ∀ a, f₁ (toLoc O D.K n a) = f₂ (toLoc O D.K n a) := by
    have := Ser.hom_ext (f₁.comp (toLoc O D.K n)) (f₂.comp (toLoc O D.K n)) fun i => by
      simp only [AlgHom.comp_apply, toLoc_X, hf₁X, hloc, hf₂]
    exact fun a => AlgHom.congr_fun this a
  refine ⟨{ toFun := fun u => kbar N (g lam) (f₂ u - f₁ u), map_add' := fun a b => ?_, map_smul' := fun o u => ?_ },
    fun a b => ?_, fun u => kbar_mem hN (hD u), fun a => ?_, fun r hr => ?_⟩
  · simp only [map_add]
    rw [show f₂ a + f₂ b - (f₁ a + f₁ b) = (f₂ a - f₁ a) + (f₂ b - f₁ b) by ring, kbar_add hN]
  · show kbar N (g lam) (f₂ (o • u) - f₁ (o • u)) = o • kbar N (g lam) (f₂ u - f₁ u)
    rw [show f₂ (o • u) - f₁ (o • u) = algebraMap O (TwistedSquareZeroRing N (g lam)) o * (f₂ u - f₁ u) by
        rw [Algebra.smul_def, map_mul, map_mul, AlgHom.commutes, AlgHom.commutes]; ring,
      show algebraMap O (TwistedSquareZeroRing N (g lam)) o = ιT N (g lam) (algebraMap O C o) from rfl, kbar_ι_mul hN, Algebra.smul_def]
  · show kbar N (g lam) (f₂ (a * b) - f₁ (a * b)) = g a * kbar N (g lam) (f₂ b - f₁ b) + g b * kbar N (g lam) (f₂ a - f₁ a)
    have e : f₂ (a * b) - f₁ (a * b) = ιT N (g lam) (g a) * (f₂ b - f₁ b) + ιT N (g lam) (g b) * (f₂ a - f₁ a) -
        (f₂ b - f₁ b) * (f₂ a - f₁ a) := by
      rw [map_mul, map_mul, ← hf₂, ← hf₂]; ring
    rw [e, twKer_mul hN (hD b) (hD a), sub_zero, kbar_add hN, kbar_ι_mul hN, kbar_ι_mul hN]
  · show kbar N (g lam) (f₂ (toLoc O D.K n a) - f₁ (toLoc O D.K n a)) = 0
    rw [hloc' a, sub_self, ← map_zero (Ideal.Quotient.mk (twist N (g lam))), kbar_mk N (g lam) hN, kap_zero]
  · show kbar N (g lam) (f₂ r - f₁ r) = g lam * g r
    rw [hsol r hr, sub_zero, hf₂, kbar_ι hN]

end ArtinAllFieldsProofs.BasePointObstruction
