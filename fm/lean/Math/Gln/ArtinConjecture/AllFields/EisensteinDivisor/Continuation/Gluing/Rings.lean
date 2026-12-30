import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Theorems.JointDefs
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.InitialPoints.Main
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Gluing.Algebra
import Gln.ArtinConjecture.AllFields.GaloisPoints.NormalityAndFlatness
noncomputable section
namespace ArtinAllFields.EisensteinContinuation₃
open ArtinSoluble ArtinSoluble.CA Gal Iwasawa IsLocalRing
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O : Type} [CommRing O] [IsCoef p O] {Th : Theory E O}
  {S T : F.Lev} {n : ℕ} {b : Frame F} {j : Fin (n + 1)} {𝒜 : Base O (n + 1) b S}

namespace Glue

theorem exists_union_auxiliary_primes (Γ : GenericLocalData Th 𝒜) {𝒬 : Set (Place p)} {𝒞 : Set (Γ.C → Prop)} (fin : 𝒞.Finite) (h : ∀ Φ ∈ 𝒞, Γ.Continues 𝒬 Φ) :
    ∃ Q : Finset F.Prime, F.prime ⁻¹' Q ⊆ 𝒬 ∧ ∀ Φ ∈ 𝒞, ∃ ν : Γ.C, (p : Γ.C) ∣ ν - 1 ∧ (GenericLocalData.Laws n b S Th Q → ν = 1) ∧
      ∀ m f, Γ.IsVal Q m f → Φ (ν ^ m * Γ.lead m f) := by
  have := fin.fintype
  choose Q sub ν a c e using fun Φ : 𝒞 => h Φ Φ.2
  refine ⟨Finset.univ.biUnion Q, fun w hw => ?_, fun Φ hΦ => ?_⟩
  · obtain ⟨Φ, -, m⟩ := Finset.mem_biUnion.1 hw
    exact sub Φ m
  have le : auxiliaryLevels (n + 1) b S (Q ⟨Φ, hΦ⟩) ⊆ auxiliaryLevels (n + 1) b S (Finset.univ.biUnion Q) := fun T h =>
    ⟨h.1, h.2.1.trans (Finset.union_subset_union_right (Finset.subset_biUnion_of_mem Q (Finset.mem_univ _))), h.2.2⟩
  exact ⟨ν ⟨Φ, hΦ⟩, a _, fun l => c _ fun T hT => l T (le hT), fun m f o => e ⟨Φ, hΦ⟩ m f (o.imp fun _ h => ⟨h.1.anti le, h.2⟩)⟩

theorem finite_root (S : F.Lev) : Finite (Root F n) :=
  .of_injective (fun α => ((⟨α.v, α.wild.mem S⟩ : S.primes), α.j)) (by rintro ⟨⟩ ⟨⟩ h; simpa using h)

variable (𝒜) in
theorem I0_eq : 𝒜.AugmentationIdealModP = Ideal.span (insert (p : 𝒜.A) (Set.range 𝒜.P.t)) := by
  rw [Base.AugmentationIdealModP, I0, fibre, Ideal.map_span, Set.image_insert_eq, map_natCast, ← Set.range_comp]; rfl

theorem over_and_ideal_eq_maximalIdeal (Γ : GenericLocalData Th 𝒜) : Over Γ.c (Matrix.vecCons (p : 𝒜.A) (Fin.init 𝒜.P.t)) 𝒜.AugmentationIdealModP ∧
    ideal (Γ.c ∘ Matrix.vecCons (p : 𝒜.A) (Fin.init 𝒜.P.t)) = maximalIdeal Γ.C := by
  have e : 𝒜.AugmentationIdealModP = RingHom.ker Γ.c ⊔ ideal (Matrix.vecCons (p : 𝒜.A) (Fin.init 𝒜.P.t)) := by
    rw [Γ.ker_c, Box.ideal_cons, sup_left_comm, ← Ideal.span_insert, ← Fin.range_snoc, Fin.snoc_init_self, I0_eq, Ideal.span_insert]
  have m : ideal (Γ.c ∘ Matrix.vecCons (p : 𝒜.A) (Fin.init 𝒜.P.t)) = maximalIdeal Γ.C := by
    rw [← Γ.max, e, Ideal.map_sup, (Ideal.map_eq_bot_iff_le_ker _).2 le_rfl, bot_sup_eq, Box.map_ideal]
  refine ⟨⟨?_, ?_, fun a ha => ?_⟩, m⟩
  · convert Γ.coord.isFrame using 1
    ext i; induction i using Fin.cases <;> simp
  · rw [m, ← pow_one (maximalIdeal _), Γ.comap_pow, pow_one, ← Γ.ker_c]
    exact sup_eq_left.2 (le_sup_left.trans e.ge)
  · obtain ⟨x, hx, r, hr, rfl⟩ := Submodule.mem_sup.1 (e.le ha)
    exact ⟨r, hr, by rw [map_add, RingHom.mem_ker.1 hx, zero_add]⟩

theorem I0_elim : ideal (Option.elim · (p : 𝒜.A) 𝒜.P.t) = 𝒜.AugmentationIdealModP := by rw [I0_eq, ideal, Option.range_eq]; rfl

theorem root_sup {α} : 𝒜.root α ⊔ 𝒜.AugmentationIdealModP = 𝒜.P.rootIdeal α ⊔ 𝒜.AugmentationIdealModP :=
  (sup_assoc ..).trans (congrArg _ (sup_eq_right.2 ((Ideal.span_mono (by simp)).trans (I0_eq 𝒜).ge)))

theorem map_rootIdeal {R R' : Type} [CommRing R] [CommRing R'] (P : GPt F n R) (f : R →+* R') (α) :
    (P.rootIdeal α).map f = (P.map f).rootIdeal α := by
  rw [GPt.rootIdeal, Ideal.map_span]
  simp [GPt.rootIdeal, Set.image_union, Set.image_image]

variable (𝒜) in
theorem comap_map (I : Ideal (Y (n + 1) b S)) : (I.map 𝒜.ι).comap 𝒜.ι = I := by
  let _ := 𝒜.ι.toAlgebra
  have : Module.Flat (Y (n + 1) b S) 𝒜.A := 𝒜.flat
  have : IsLocalHom (algebraMap (Y (n + 1) b S) 𝒜.A) := 𝒜.isStalk.2.1
  have := Module.FaithfullyFlat.of_flat_of_isLocalHom (A := Y (n + 1) b S) (B := 𝒜.A)
  exact Ideal.comap_map_eq_self_of_faithfullyFlat (B := 𝒜.A) _

variable (𝒜) in
theorem root_faces (h : Clean (n + 1) b S) (α : Root F (n + 1)) (s : Set _) :
    letI J := 𝒜.P.rootIdeal α ⊔ Ideal.span ((Option.elim · (p : 𝒜.A) 𝒜.P.t) '' s)
    J.IsPrime ∧ ∀ i ∉ s, i.elim (p : 𝒜.A) 𝒜.P.t ∉ J := by
  obtain ⟨c, rfl⟩ := s.toFinite.exists_finset_coe
  let _ := 𝒜.ι.toAlgebra
  have : Module.Flat (Y (n + 1) b S) 𝒜.A := 𝒜.flat
  have v (i : Option _) : 𝒜.ι (i.elim (p : Y _ b S) (upt (n + 1) b S).t) = i.elim (p : 𝒜.A) 𝒜.P.t := by
    cases i; exacts [map_natCast _ _, rfl]
  rw [show _ ⊔ _ = ((upt (n + 1) b S).rootIdeal α ⊔ face p (upt (n + 1) b S).t c).map 𝒜.ι by
    rw [Ideal.map_sup, map_rootIdeal, face, Ideal.map_span, Set.image_image, funext v]; rfl]
  refine ⟨((h.nice_root α).of_flat c 𝒜.A (by rw [← 𝒜.max, ringJacobson_eq_maximalIdeal]; rfl)).1, fun i hi => ?_⟩
  rw [← v, ← Ideal.mem_comap, comap_map]
  exact (h.nice_root α).notMem c hi

variable (𝒜) in
theorem root_primes (h : Clean (n + 1) b S) (α : Root F (n + 1)) : (𝒜.root α).IsPrime ∧ (p : 𝒜.A) ∉ 𝒜.root α ∧
    (𝒜.root α ⊔ Ideal.span {(p : 𝒜.A)}).IsPrime ∧ (𝒜.root α ⊔ 𝒜.AugmentationIdealModP).IsPrime := by
  have a := root_faces 𝒜 h α {some (Fin.last n)}
  have c := (root_faces 𝒜 h α {some (Fin.last n), none}).1
  have d := (root_faces 𝒜 h α .univ).1
  rw [Set.image_singleton] at a
  rw [Set.image_pair, Ideal.span_insert, ← sup_assoc] at c
  rw [Set.image_univ, ← ideal, I0_elim, ← root_sup] at d
  exact ⟨a.1, a.2 none (by simp), c, d⟩

variable {Γ : GenericLocalData Th 𝒜} {α : Root F (n + 1)} {d : 𝒜.A → 𝒜.A ⧸ 𝒜.root α}

theorem reg_cancel {z : Ideal 𝒜.A} [z.IsPrime] (le : 𝒜.AugmentationIdealModP ≤ z) {e : ℕ} {x : Γ.C} (h : Γ.Reg z (p ^ e * x)) : Γ.Reg z x := by
  obtain ⟨o, m⟩ := over_and_ideal_eq_maximalIdeal Γ
  rw [GenericLocalData.Reg, ← m] at h ⊢
  exact .of_pow_mul o.frame (o.comap.trans_le le) o.smooth 0 e (by simpa using h)

theorem flat {x : Γ.C} (h : Γ.Flat α x) (hd : 𝒜.IsFlagDer α d) :
    Flat Γ.c (maximalIdeal _) 𝒜.AugmentationIdealModP (𝒜.root α ⊔ 𝒜.AugmentationIdealModP) (Ideal.Quotient.mk _) d x := fun k =>
  let ⟨s, a, r, e, w⟩ := h k; ⟨s, a, r, e, by simpa [Algebra.smul_def] using w d hd⟩

theorem pow_dvd {x : Γ.C} (hd : 𝒜.IsFlagDer α d) (h : Flat Γ.c (maximalIdeal _) 𝒜.AugmentationIdealModP (𝒜.root α ⊔ 𝒜.AugmentationIdealModP) (Ideal.Quotient.mk _) d x)
    {e : ℕ} {s : 𝒜.A} (dvd : (p : Γ.C) ^ e ∣ x - Γ.c s) : (p : 𝒜.A ⧸ 𝒜.root α) ^ e ∣ d s := by
  obtain ⟨p₁, ne, p₂, p₃⟩ := root_primes 𝒜 Γ.ready.toClean α
  obtain ⟨y, hy⟩ := dvd
  have dt i : d (𝒜.P.t i) = 0 := congrFun (congrArg GPt.t hd.flag) i
  have pr (K : Ideal 𝒜.A) [(𝒜.root α ⊔ K).IsPrime] : (K.map (Ideal.Quotient.mk (𝒜.root α))).IsPrime := by
    simpa [Ideal.map_sup] using Ideal.isPrime_map_quotientMk_of_isPrime (le_sup_left : 𝒜.root α ≤ 𝒜.root α ⊔ K)
  have := pr 𝒜.AugmentationIdealModP
  have reg : Γ.Reg (𝒜.root α ⊔ 𝒜.AugmentationIdealModP) y := reg_cancel le_sup_right (by rw [← hy, sub_eq_add_neg]; exact h.regAt.add (regAt_map s).neg)
  rw [show x = Γ.c s + Γ.c (p ^ e : ℕ) * y by simp [← hy]] at h
  obtain ⟨c, hc, k⟩ := h.dvd hd.der reg ⟨_, I0_eq 𝒜, by simp [dt, der_nat hd.der]⟩ (der_nat hd.der _) (dt _)
    (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))) Γ.comap_pow (Ideal.comap_map_quotientMk _ _).le
  have prime : Prime (p : 𝒜.A ⧸ 𝒜.root α) := (Ideal.span_singleton_prime (mt (Ideal.Quotient.eq_zero_iff_mem (a := (p : 𝒜.A))).1 ne)).1
    (by simpa [Ideal.map_span] using pr (Ideal.span {(p : 𝒜.A)}))
  exact prime.pow_dvd_of_dvd_mul_left e (fun x => hc (Ideal.mem_of_dvd _ x
    (Ideal.mem_map_of_mem (Ideal.Quotient.mk _) ((I0_eq 𝒜).ge (Ideal.subset_span (.inl rfl)))))) (by simpa using k)

end Glue
end ArtinAllFields.EisensteinContinuation₃
