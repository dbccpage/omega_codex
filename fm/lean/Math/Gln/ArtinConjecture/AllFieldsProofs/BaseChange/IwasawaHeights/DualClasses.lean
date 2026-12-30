import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Links.Defs
import Gln.ArtinConjecture.AllFields.GaloisPoints.ContributingFamilies
import Gln.ArtinConjecture.AllFields.Monodromy.Lemmas
import Gln.ArtinConjecture.AllFields.BaseChange.Towers.UnitsKummerClasses
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.LimitFields.Main
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Main

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.IwasawaPointHeight
open ArtinAllFields ArtinSoluble Iwasawa IsLocalRing Fld BaseChange₃

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S U : F.Lev}

theorem exists_dual (h1 : Gal.HomsTrivialOffAreMultiples (S ⊔ U) S.primes) {v : F.Prime} (hv : v ∈ S.primes)
    (π : ↥(v.place.D ⊓ F.G) →ₜ* Multiplicative ℤ_[p]) :
    ∃ η ∈ (S ⊔ U).homs ℤ_[p],
      (∀ (g : F.G) (hg : ↑g ∈ v.place.D), η g = (π ⟨g, hg, g.2⟩).toAdd) ∧
      (∀ u ∈ S.primes, u ≠ v → ∀ g : F.G, ↑g ∈ u.place.D → η g = 0) ∧
      ((∀ x : ↥(v.place.D ⊓ F.G), (x : 𝔾 p) ∈ v.place.I → π x = 1) → η ∈ U.homs ℤ_[p]) := by
  let π' : v.D →ₜ* Multiplicative ℤ_[p] := π
  let φ : v.H →* Multiplicative ℤ_[p] := QuotientGroup.lift (clKer v.D .univ) π'.toMonoidHom fun x hx =>
    IsFiniteZpModule.eq_one fun W => clKer_le_comap_open π' W (IsFiniteZpModule.exists_pow_mem W) (fun w hw => absurd (Set.mem_univ w) hw) hx
  have hvT : v ∈ (S ⊔ U).primes := (Lev.mem_primes _).2 (.inl (S.mem_primes.1 hv))
  let f : (S ⊔ U).H →* Multiplicative ℤ_[p] := φ.comp ((S ⊔ U).proj ⟨v, hvT⟩).toMonoidHom
  obtain ⟨η, hη, eq⟩ := exists_hom (S := S ⊔ U) (V := {w | w ∈ U ∧ w.IsDeep F.G ∧ w ∉ S})
    (fun g hg w hw => ⟨(U.smul_mem_iff hg).2 hw.1, hw.2.1.smul hg, mt (S.smul_mem_iff hg).1 hw.2.2⟩)
    (fun w hw => ⟨.inr hw.1, hw.2.1⟩) (fun η hη h => h1 η hη fun u hu hd g hg => by
      obtain ⟨h2, h3⟩ := Finset.mem_sdiff.1 hu
      rw [Lev.mem_primes] at h2 h3
      exact h _ ⟨h2.resolve_left h3, hd, h3⟩ g hg) f
  have off : ∀ w ∈ S, F.prime w ≠ v → ∀ g : F.G, ↑g ∈ w.D → η g = 0 := fun w hw ne g hg => by
    rw [eq w (.inl hw) (fun k => k.2.2 hw) g hg,
      (S ⊔ U).loc_eq_incl (F.prime w) (F.mover_mem w) (F.mover_smul w)]
    show (φ ((S ⊔ U).proj ⟨v, hvT⟩ _)).toAdd = 0
    rw [Lev.proj_incl_of_ne _ ne.symm, map_one, toAdd_one]
  have val : ∀ w ∈ S, ∀ (g : F.G) (hg : ↑g ∈ w.D) (a : 𝔾 p) (ha : a ∈ F.G) (_ : a • w = v.place)
      (hx : a * g * a⁻¹ ∈ v.place.D ⊓ F.G), η g = (π ⟨_, hx⟩).toAdd := fun w hw g hg a ha e hx => by
    rw [eq w (.inl hw) (fun k => k.2.2 hw) g hg, (S ⊔ U).loc_eq_incl v ha e]
    show (φ ((S ⊔ U).proj ⟨v, hvT⟩ ((S ⊔ U).incl v _))).toAdd = _
    rw [(S ⊔ U).proj_incl ⟨v, hvT⟩, cl_of_mem hx]
    rfl
  refine ⟨η, hη, fun g hg => ?_, fun u hu ne g hg => off _ (S.mem_primes.1 hu) (by rwa [prime_place]) g hg, fun hπ => ?_⟩
  · rw [val _ (S.mem_primes.1 hv) g hg 1 (one_mem _) (one_smul _ _) (by simpa using And.intro hg g.2)]
    exact congrArg (fun x => (π x).toAdd) (Subtype.ext (by simp))
  · obtain ⟨add, cont, unr⟩ := (S ⊔ U).mem_homs_padic.1 hη
    refine U.mem_homs_padic.2 ⟨add, cont, fun w hw g hg => ?_⟩
    by_cases hwS : w ∈ S
    · by_cases e : F.prime w = v
      · subst e
        have hI : F.mover w * g * (F.mover w)⁻¹ ∈ (F.prime w).place.I := by
          rw [← F.mover_smul]; exact Place.conj_mem_I_smul.2 hg
        rw [val w hwS g (w.I_le_D hg) _ (F.mover_mem w) (F.mover_smul w) (Lev.mover_conj_mem.2 ⟨w.I_le_D hg, g.2⟩),
          hπ _ hI, toAdd_one]
      · exact off w hwS e g (w.I_le_D hg)
    · exact unr w (fun h => h.elim hwS hw) g hg

theorem not_isOfFinOrder {η : F.G → ℤ_[p]} (hη : η ∈ U.homs ℤ_[p]) {g : F.G} (h : η g = 1) :
    ¬ IsOfFinOrder (U.toCl g) := fun hfin => by
  obtain ⟨k, hk, e⟩ := isOfFinOrder_iff_pow_eq_one.1 hfin
  obtain ⟨f, hf⟩ := U.mem_homs_iff.1 hη
  have := congrArg (fun c => (f c).toAdd) e
  simp [← hf, h, hk.ne'] at this

theorem sub_one_mem_nonZeroDivisors {c : U.LevelClassGroup} (h : ¬ IsOfFinOrder c) : of ℤ_[p] c - 1 ∈ nonZeroDivisors U.Λ := by
  have := (Iwasawa.isPrimitive_aeval (A := ℤ_[p]) h (P := Polynomial.X - 1) (by
    rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one]
    exact Polynomial.X_sub_C_ne_zero 1)).mem_nonZeroDivisors
  simpa using this

theorem exists_pair (h1 : Gal.HomsTrivialOffAreMultiples (S ⊔ U) S.primes) {ι : Type} {v : ι → F.Prime} (inj : v.Injective)
    (hv : ∀ i, v i ∈ S.primes) {τ φ : ι → F.G} (h : ∀ i, Marked.IsDeep ⟨(v i).place, τ i, φ i⟩ F.G) (i : ι) :
    ∃ a b : F.G → ℤ_[p], a ∈ (S ⊔ U).homs ℤ_[p] ∧ b ∈ (S ⊔ U).homs ℤ_[p] ∧ b ∈ U.homs ℤ_[p] ∧
      a (τ i) = 1 ∧ a (φ i) = 0 ∧ b (τ i) = 0 ∧ b (φ i) = 1 ∧
      ∀ j ≠ i, a (τ j) = 0 ∧ a (φ j) = 0 ∧ b (τ j) = 0 ∧ b (φ j) = 0 := by
  obtain ⟨f, f1, f2, -⟩ := Marked.IsDeep.exists_coords (K := F.K) (h i)
  obtain ⟨u, u1, u2⟩ := Place.exists_unramChar F.K (v i).place
  let π : ↥((v i).place.D ⊓ F.G) →ₜ* Multiplicative ℤ_[p] :=
    ⟨MonoidHom.mk' (fun x => Multiplicative.ofAdd (f x).toAdd.1) fun x y => by
      rw [map_mul, toAdd_mul, Prod.fst_add, ofAdd_add],
     continuous_ofAdd.comp (continuous_fst.comp (continuous_toAdd.comp f.continuous))⟩
  obtain ⟨a, ha, a1, a2, -⟩ := exists_dual h1 (hv i) π
  obtain ⟨b, hb, b1, b2, b3⟩ := exists_dual h1 (hv i) u
  have Dτ : ∀ j, (τ j : 𝔾 p) ∈ (v j).place.D := fun j => (v j).place.I_le_D (h j).isTau.1.1
  have Dφ : ∀ j, (φ j : 𝔾 p) ∈ (v j).place.D := fun j => (h j).isFrob.mem_D
  refine ⟨a, b, ha, hb, b3 u1, ?_, ?_, ?_, ?_, fun j ne => ⟨a2 _ (hv j) (inj.ne ne) _ (Dτ j),
    a2 _ (hv j) (inj.ne ne) _ (Dφ j), b2 _ (hv j) (inj.ne ne) _ (Dτ j), b2 _ (hv j) (inj.ne ne) _ (Dφ j)⟩⟩
  · rw [a1 _ (Dτ i)]; show (f ⟨_, Dτ i, (τ i).2⟩).toAdd.1 = 1; rw [f1 ⟨_, Dτ i, (τ i).2⟩ rfl]; rfl
  · rw [a1 _ (Dφ i)]; show (f ⟨_, Dφ i, (φ i).2⟩).toAdd.1 = 0; rw [f2 ⟨_, Dφ i, (φ i).2⟩ rfl]; rfl
  · rw [b1 _ (Dτ i), u1 ⟨_, Dτ i, (τ i).2⟩ (h i).isTau.1.1, toAdd_one]
  · rw [b1 _ (Dφ i), u2 ⟨_, Dφ i, (φ i).2⟩ (h i).isFrob, toAdd_ofAdd]

theorem isFree (h1 : Gal.HomsTrivialOffAreMultiples (S ⊔ U) S.primes) {ι : Type} {v : ι → F.Prime} (inj : v.Injective)
    (hv : ∀ i, v i ∈ S.primes) {τ φ : ι → F.G} (h : ∀ i, Marked.IsDeep ⟨(v i).place, τ i, φ i⟩ F.G) :
    IsFreeFamily p (Sum.elim (fun i => (S ⊔ U).toCl (τ i)) fun i => (S ⊔ U).toCl (φ i)) ∧
      ∀ i, of ℤ_[p] (U.toCl (φ i)) - 1 ∈ nonZeroDivisors U.Λ := by
  have mk : ∀ η ∈ (S ⊔ U).homs ℤ_[p], ∃ π : (S ⊔ U).LevelClassGroup →ₜ* Multiplicative ℤ_[p],
      ∀ g, π ((S ⊔ U).toCl g) = Multiplicative.ofAdd (η g) := fun η hη => by
    obtain ⟨f, hf⟩ := (S ⊔ U).mem_homs_iff.1 hη
    exact ⟨⟨f, IsFiniteZpModule.continuous f⟩, fun g => by rw [hf, ofAdd_toAdd]; rfl⟩
  refine ⟨?_, fun i => ?_⟩
  · rintro (i | i) <;> obtain ⟨a, b, ha, hb, -, aτ, aφ, bτ, bφ, o⟩ := exists_pair h1 inj hv h i
    · obtain ⟨π, hπ⟩ := mk a ha
      refine ⟨π, by simp [hπ, aτ], ?_⟩
      rintro (j | j) ne
      · simp [hπ, (o j (by simpa using ne)).1]
      · by_cases e : j = i
        · simp [hπ, e, aφ]
        · simp [hπ, (o j e).2.1]
    · obtain ⟨π, hπ⟩ := mk b hb
      refine ⟨π, by simp [hπ, bφ], ?_⟩
      rintro (j | j) ne
      · by_cases e : j = i
        · simp [hπ, e, bτ]
        · simp [hπ, (o j e).2.2.1]
      · simp [hπ, (o j (by simpa using ne)).2.2.2]
  · obtain ⟨a, b, -, -, hb, -, -, -, bφ, -⟩ := exists_pair h1 inj hv h i
    exact sub_one_mem_nonZeroDivisors (not_isOfFinOrder hb bφ)

theorem exists_infinite_order (hS : S.IsDeep) (h1 : Gal.HomsTrivialOffAreMultiples (S ⊔ U) S.primes) {w : Place p}
    (hw : w ∈ S) (hw' : w ∉ U) : ∃ g : F.G, ↑g ∈ w.D ∧ ¬ IsOfFinOrder (U.toCl g) := by
  have deep : w.IsDeep F.G := (hS w hw).resolve_left fun h => hw' (U.isLevel.pPlaces_subset h)
  obtain ⟨q, rfl, ov⟩ := deep.1.exists_marked F.K
  have hq : q.IsDeep F.G := ⟨ov, deep⟩
  have m := F.mover_mem q.w
  have hq' : Marked.IsDeep ⟨(F.prime q.w).place, F.mover q.w * q.τ * (F.mover q.w)⁻¹, F.mover q.w * q.φ * (F.mover q.w)⁻¹⟩ F.G := by
    rw [← F.mover_smul]
    exact hq.conj (g := F.mover q.w) fun x => Place.Aux.conj_iff m x
  let g : F.G := ⟨q.φ, hq.isFrob.1⟩
  let a : F.G := ⟨F.mover q.w, m⟩
  obtain ⟨-, b, -, -, hb, -, -, -, bφ, -⟩ := exists_pair h1 (ι := Unit) (v := fun _ => F.prime q.w)
    (Function.injective_of_subsingleton _) (fun _ => S.prime_mem_primes.2 hw)
    (τ := fun _ => a * ⟨q.τ, hq.isTau.1.2⟩ * a⁻¹) (φ := fun _ => a * g * a⁻¹) (fun _ => hq') ()
  have := not_isOfFinOrder hb bφ
  rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm] at this
  exact ⟨g, hq.isFrob.mem_D, this⟩

end ArtinAllFieldsProofs.IwasawaPointHeight
