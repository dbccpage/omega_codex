import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.DescentAlgebra
import Gln.ArtinConjecture.AllFields.CharacterSpaces.NaturalFunctions
import Gln.ArtinConjecture.SolubleLayers.Algebra.CohenMacaulay.FlatColonIdeals
noncomputable section
namespace ArtinAllFields.AllTwists
open ArtinSoluble Iwasawa IsLocalRing EisensteinLadder EisensteinLadder.Desc
variable {A C R : Type} [CommRing A] [CommRing C] [CommRing R]

def IsRegularModAll (f : A →+* C) (c : C) : Prop := ∀ s b, f s ∣ c * b → f s ∣ b

namespace IsRegularModAll
variable {f : A →+* C} {a b c : C}
theorem of_dvd (h : IsRegularModAll f c) (d : a ∣ c) : IsRegularModAll f a := fun s b m => h s b (m.trans (mul_dvd_mul_right d b))
theorem pow (h : IsRegularModAll f c) : ∀ k : ℕ, IsRegularModAll f (c ^ k)
  | 0 => fun _ _ => by simp
  | k + 1 => fun s b m => h s b (h.pow k s _ (by rwa [← mul_assoc, ← pow_succ]))
theorem of_nil (h : IsRegularModAll f c) (n : IsNilpotent (a - c)) : IsRegularModAll f a := by
  obtain ⟨k, e⟩ := n.neg
  have := sub_dvd_pow_sub_pow c (-(a - c)) k
  rw [e] at this
  exact (h.pow k).of_dvd (by simpa using this)
theorem cancel (h : IsRegularModAll f c) (d : c * a ∣ c * b) : a ∣ b := by
  refine d.imp fun x e => ?_
  simpa [sub_eq_zero] using h 0 (b - a * x) ⟨0, by linear_combination e⟩

theorem swap (h : IsRegularModAll f c) {s : A} (hs : ∀ b, f s * b = 0 → b = 0) (d : c ∣ f s * b) : c ∣ b := by
  obtain ⟨x, e⟩ := d
  obtain ⟨z, rfl⟩ := h s x ⟨b, e.symm⟩
  exact ⟨z, sub_eq_zero.1 (hs _ (by linear_combination e))⟩
end IsRegularModAll

theorem exists_dvd_mul_of_artinian [IsNoetherianRing C] {b c : C} (M : Submonoid C)
    (H : ∀ (R : Type) [CommRing R] [IsLocalRing R] [IsArtinianRing R] (g : C →+* R), (∀ s ∈ M, IsUnit (g s)) → g c ∣ g b) :
    ∃ s ∈ M, c ∣ s * b := by
  by_contra! n
  obtain ⟨𝔭, _, le, dj⟩ := Ideal.exists_le_prime_disjoint (Submodule.comap (LinearMap.mulRight C b) (Ideal.span {c})) M
    (Set.disjoint_left.2 fun s a m => n s m (Ideal.mem_span_singleton.1 a))
  have : algebraMap C (Localization.AtPrime 𝔭) b ∈ (Ideal.span {c}).map (algebraMap C _) := AdicCompletionLimits.mem_of_forall_artinian_map_eq_zero₂ fun R _ _ _ q _ k => by
    have := H R (q.comp (algebraMap C _)) fun s m =>
      (IsLocalization.map_units _ (⟨s, Set.disjoint_right.1 dj m⟩ : 𝔭.primeCompl)).map q
    rwa [RingHom.comp_apply, k (Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self c)), zero_dvd_iff] at this
  obtain ⟨s, a, m⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff 𝔭.primeCompl _ _ _).1 this
  exact a (le m)

theorem dvd_of_forall_artinianLocal_dvd [IsNoetherianRing C] {b c : C}
    (H : ∀ (R : Type) [CommRing R] [IsLocalRing R] [IsArtinianRing R] (g : C →+* R), g c ∣ g b) : c ∣ b := by
  simpa using exists_dvd_mul_of_artinian ⊥ fun R _ _ _ g _ => H R g

variable {p : ℕ} [Fact p.Prime] {O Γ Γ' Δ : Type} [CommRing O] [IsCoef p O] [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ]
  [CommGroup Γ'] [TopologicalSpace Γ'] [IsFiniteZpModule p Γ'] [CommGroup Δ] [TopologicalSpace Δ] [IsFiniteZpModule p Δ]
include p

variable (Δ) in
theorem exists_flat' [CA.IsCNL A] [PComplete p A] (M : Submonoid A) (K : Ideal A) :
    ∃ (C : Type) (_ : CommRing C) (_ : IsNoetherianRing C) (v : Pt A Δ C) (f : A →+* C), f = v.comp (algebraMap A _) ∧
      (∀ a ∈ M, IsUnit (f a)) ∧ K ≤ RingHom.ker f ∧ (∀ a, IsOfFinOrder a → v.chr a = 1) ∧
      (∀ s, RegMod s K → ∀ b, f s * b = 0 → b = 0) ∧ (∀ μ, IsPrimitive μ → IsRegularModAll f (v μ)) ∧
      ∀ {R : Type} [CommRing R] (y : Pt A Δ R), (∀ a ∈ M, IsUnit (y.comp (algebraMap A _) a)) → K ≤ RingHom.ker (y.comp (algebraMap A _)) →
        (∀ a, IsOfFinOrder a → y.chr a = 1) → ∃ g, y = v.map g := by
  obtain ⟨Θ, _, _, _, _, q, su, ker⟩ : ∃ (Θ : Type) (_ : CommGroup Θ) (_ : TopologicalSpace Θ) (_ : IsFiniteZpModule p Θ) (_ : IsMulTorsionFree Θ)
      (q : Δ →ₜ* Θ), Function.Surjective q ∧ ∀ a, q a = 1 ↔ IsOfFinOrder a :=
    ⟨Δ ⧸ CommGroup.torsion Δ, inferInstance, inferInstance, inferInstance, inferInstance, ⟨QuotientGroup.mk' _, continuous_quot_mk⟩,
      QuotientGroup.mk_surjective, QuotientGroup.eq_one_iff⟩
  let i := algebraMap A (Iwasawa A Θ)
  obtain ⟨L, _, _, _⟩ : ∃ (L : Type) (_ : CommRing L) (_ : Algebra (Iwasawa A Θ) L), IsLocalization (M.map i) L :=
    ⟨Localization (M.map i), inferInstance, inferInstance, inferInstance⟩
  have := IsLocalization.flat L (M.map i)
  have := IsLocalization.isNoetherianRing (M.map i) L inferInstance
  let j := algebraMap (Iwasawa A Θ) L
  let π := Ideal.Quotient.mk ((K.map i).map j)
  refine ⟨L ⧸ (K.map i).map j, inferInstance, inferInstance, Pt.pull (π.comp j) q, (π.comp j).comp i, RingHom.ext fun a => ?_,
    fun a m => (IsLocalization.map_units L (⟨_, a, m, rfl⟩ : M.map i)).map π,
    fun a m => Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem j (Ideal.mem_map_of_mem i m)),
    fun a h => by rw [Pt.chr_pull, (ker a).2 h, map_one], fun s h b e => ?_, fun μ h s b d => ?_, fun y u k t => ?_⟩
  · rw [RingHom.comp_apply (Pt.pull _ _), Pt.pull_apply, AlgHom.commutes]; rfl
  · obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact Ideal.Quotient.eq_zero_iff_mem.2 (FlatColon.mem (a := i s) (fun c => FlatColon.mem h) (Ideal.Quotient.eq_zero_iff_mem.1 e))
  · obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    have e (b) : π (j (i s)) ∣ π b ↔ b ∈ ((Ideal.span {s} ⊔ K).map i).map j := by
      rw [Ideal.map_sup, Ideal.map_sup, ← Ideal.mem_quotient_iff_mem_sup]
      simp only [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton, π]
    refine (e b).2 (FlatColon.mem (a := push A q μ) (fun c => ?_) ((e _).1 d))
    generalize Ideal.span {s} ⊔ K = J
    have : PComplete p (ResidueField A) := .of_isNilpotent ⟨1, by
      rw [pow_one, ← map_natCast (residue A), residue_eq_zero_iff]; exact PComplete.mem_maximalIdeal p A⟩
    have pr : IsPrimitive (push A q μ) := fun n => (isPrimitive_iff q fun a => (ker a).1).1 h n.eq_zero
    have := complete_of_finite (I := maximalIdeal A) inferInstance (.of_surjective (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective)
    have r := pr.mapCoeff_mem_nonZeroDivisors (Ideal.Quotient.mk J) ((maximalIdeal A).map (Ideal.Quotient.mk J))
      fun a m => Ideal.le_radical (Ideal.mem_map_of_mem _ m)
    have k := ker_mapCoeff (G := Θ) (Ideal.Quotient.mk J) (IsNoetherian.noetherian _)
    rw [Ideal.mk_ker] at k
    rw [← k, RingHom.mem_ker, map_mul]
    exact r.1 _
  · obtain ⟨z, rfl⟩ := y.exists_eq_pull su fun a h => t a ((ker a).1 h)
    have e : (z.pull q).comp (algebraMap A _) = z.comp i := RingHom.ext fun a => congrArg z ((push A q).commutes a)
    rw [e] at u k
    obtain ⟨g, rfl⟩ : ∃ g : L →+* _, g.comp j = z := ⟨_, IsLocalization.lift_comp (M := M.map i) (by rintro ⟨_, a, m, rfl⟩; exact u a m)⟩
    exact ⟨Ideal.Quotient.lift _ g ((Ideal.map_le_iff_le_comap (K := RingHom.ker g)).2 (Ideal.map_le_iff_le_comap.2 k)), rfl⟩

theorem aug_prodEquiv (μ) : mapCoeff Δ (aug O Γ).toRingHom (prodEquiv O Γ Δ μ) = push O (.snd Γ Δ) μ := by
  have : (push O (.snd Γ Δ)).toRingHom = Pt.germ (aug O Γ).toRingHom Δ :=
    ringHom_ext' (maximalIdeal _) (PComplete.mem_maximalIdeal p _) (fun g => by simp [isUnit_iff]) (fun a => by simp)
      fun g => by simp [Pt.germ_of, Pt.coe_chr]
  exact (RingHom.congr_fun this μ).symm

variable (Δ) in
theorem exists_flat (M : Submonoid (Iwasawa O Γ)) (K : Ideal (Iwasawa O Γ)) :
    ∃ (C : Type) (_ : CommRing C) (_ : IsNoetherianRing C) (v : Pt O (Γ × Δ) C),
      (∀ a ∈ M, IsUnit (v.fst a)) ∧ K ≤ RingHom.ker v.fst ∧ tors O _ ≤ RingHom.ker v.snd ∧
      (∀ s, RegMod s K → ∀ b, v.fst s * b = 0 → b = 0) ∧ (∀ μ, IsPrimitive (push O (.snd Γ Δ) μ) → IsRegularModAll v.fst (v μ)) ∧
      ∀ {R : Type} [CommRing R] (y : Pt O (Γ × Δ) R), (∀ a ∈ M, IsUnit (y.fst a)) → K ≤ RingHom.ker y.fst →
        tors O _ ≤ RingHom.ker y.snd → ∃ g, y = v.map g := by
  have : CA.IsCNL (Iwasawa O Γ) := {}
  obtain ⟨C, _, _, v, f, rfl, a, b, c, d, e, l⟩ := exists_flat' Δ M K
  let ε := (prodEquiv O Γ Δ).toAlgHom.toRingHom
  have h1 {R : Type} [CommRing R] (v : Pt (Iwasawa O Γ) Δ R) : Pt.fst (v.comp ε) = v.comp (algebraMap _ _) :=
    RingHom.ext fun a => congrArg v (prodEquiv_push_inl a)
  have h2 {R : Type} [CommRing R] (v : Pt (Iwasawa O Γ) Δ R) : tors O _ ≤ RingHom.ker (Pt.snd (v.comp ε)) ↔ ∀ a, IsOfFinOrder a → v.chr a = 1 := by
    have : (Pt.snd (v.comp ε)).chr = v.chr := by ext a; simp [Pt.coe_chr, ε, prodEquiv_of]
    rw [tors, Pt.augIdeal_le_ker, this]; rfl
  refine ⟨C, inferInstance, inferInstance, v.comp ε, ?_⟩
  rw [h1, h2]
  refine ⟨a, b, c, d, fun μ h => e _ ?_, fun {R} _ y => ?_⟩
  · have : IsLocalHom (aug O Γ).toRingHom := ⟨fun a => (isUnit_iff a).2⟩
    rwa [← aug_prodEquiv, isPrimitive_mapCoeff] at h
  obtain ⟨z, rfl⟩ : ∃ z : Pt (Iwasawa O Γ) Δ R, z.comp ε = y :=
    ⟨y.comp (prodEquiv O Γ Δ).symm.toAlgHom.toRingHom, RingHom.ext fun a => congrArg y ((prodEquiv O Γ Δ).symm_apply_apply a)⟩
  rw [h1, h2]
  exact fun a b c => (l z a b c).imp fun g e => by rw [e]; rfl

theorem exists_pair (J : Ideal R) [IsAdicComplete J R] (hp : (p : R) ∈ J) {i : Γ →ₜ* Γ'} (r : Γ' →ₜ* Γ) {y : Pt O (Γ × Δ) R} {x : Pt O Γ' R}
    (e : x.pull i = y.fst) (h : ∀ t, (x.chr (t / i (r t)) : R) - 1 ∈ J) : ∃ z : Pt O (Γ' × Δ) R, z.fst = x ∧ z.pull (i.prodMap (.id _)) = y := by
  let η : Γ' × Δ →* Rˣ := (x.chr.comp (MonoidHom.id _ / (i.comp r).toMonoidHom)).comp (.fst _ _)
  have hη (a) : (η a : R) - 1 ∈ J := h a.1
  have c (a b) : y.chr (a, b) = x.chr (i a) * y.snd.chr b := by
    rw [← Pt.chr_pull, e, Pt.chr_pull, Pt.chr_pull, ← map_mul]; simp
  have h' (t) : (x.chr (i (r t)) : R) - x.chr t ∈ J := by
    have := J.neg_mem (J.mul_mem_right (x.chr (i (r t)) : R) (h t))
    rwa [sub_mul, ← Units.val_mul, ← map_mul, div_mul_cancel, one_mul, neg_sub] at this
  have m := (y.pull (r.prodMap (.id _))).twist_sub_mem hη
  have k (a b) : ((y.pull (r.prodMap (.id _))).twist η).chr (a, b) = x.chr a * y.snd.chr b := by
    rw [Pt.chr_twist _ ⟨J, inferInstance, hp, hη⟩, MonoidHom.mul_apply, Pt.chr_pull]
    change y.chr (r a, b) * x.chr (a / i (r a)) = _
    rw [c, mul_right_comm, ← map_mul, mul_div_cancel]
  generalize (y.pull (r.prodMap (.id _))).twist η = z at m k
  refine ⟨z, Pt.ext_of_sub_mem J hp (fun μ => ?_) (MonoidHom.ext fun a => ?_), Pt.ext_of_sub_mem J hp (fun μ => ?_) (MonoidHom.ext fun a => ?_)⟩
  · have a := m (push O (.inl _ _) μ)
    have : (y.pull (r.prodMap (.id _))).pull (.inl _ _) = x.pull (i.comp r) := by rw [← x.pull_pull, e, Pt.pull_pull, Pt.pull_pull]; rfl
    rw [← Pt.pull_apply, ← Pt.pull_apply, this] at a
    simpa using add_mem a (x.pull_sub_mem (φ := i.comp r) (ψ := .id _) h' μ)
  · rw [Pt.chr_pull]; exact (k a 1).trans (by rw [map_one, mul_one])
  · have a := m (push O (i.prodMap (.id _)) μ)
    rw [← Pt.pull_apply, ← Pt.pull_apply, Pt.pull_pull] at a
    simpa using add_mem a (y.pull_sub_mem (φ := (r.prodMap (.id _)).comp (i.prodMap (.id _))) (ψ := .id _) (J := J) (fun (a, b) => by
      change (y.chr (r (i a), b) : R) - y.chr (a, b) ∈ J
      rw [c, c, Units.val_mul, Units.val_mul, ← sub_mul]; exact J.mul_mem_right _ (h' _)) μ)
  · rw [Pt.chr_pull]; exact (k _ _).trans (c _ _).symm

end ArtinAllFields.AllTwists
