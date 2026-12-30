import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.AuxiliaryFields.Defs
open ArtinSoluble ArtinAllFields.Gal Filter
open scoped Classical
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.AuxiliaryFields.GrunwaldWang₂
open ArtinAllFields.EF.EveryFieldAutomorphy
variable {p : ℕ} [Fact p.Prime]

theorem keeps_values {D D' : Setting p} {X X' : Finset ℕ} (g : Guards D X X') (a : Further D X X' D') {M : ℕ}
    {χ : 𝔾 p → ZMod (p ^ M)} (hχ : Unr D D.F M χ) : ∀ x ∈ D.Γ, ∃ y ∈ D'.Γ, χ y = χ x := by
  have hK : ∀ x ∈ D.K.G, x ∈ D.F.toSubgroup ⊓ D.E.E := fun x hx => ⟨D.K_le_F hx, D.K.le hx⟩
  let r : 𝔾 p → Multiplicative (ZMod (p ^ M)) := fun x => Multiplicative.ofAdd (χ x)
  have mul : ∀ x ∈ D.K.G, ∀ y ∈ D.K.G, r (x * y) = r x * r y := fun x hx y hy => by
    simp only [r, ← ofAdd_add, hχ.add x (hK x hx) y (hK y hy)]
  have cl : IsClosed {x : D.K.G | r x = 1} := by
    let i : D.K.G → (D.F.toSubgroup ⊓ D.E.E : Subgroup (𝔾 p)) := fun x => ⟨x, hK x x.2⟩
    have hi : Continuous i := Continuous.subtype_mk continuous_subtype_val _
    have : {x : D.K.G | r x = 1} = i ⁻¹' {y | χ y = 0} := by
      ext x; simp [r, i]
    rw [this]
    exact (hχ.cont.isClosed_fiber 0).preimage hi
  have unr : ∀ w ∉ pPlaces p, ∀ x ∈ w.I ⊓ D.K.G, r x = 1 := fun w _ x hx => by
    simp [r, hχ.unr w x (hK x hx.2) hx.1]
  have e := Further.image a g mul cl unr
  intro x hx
  obtain ⟨y, hy, h⟩ : r x ∈ r '' D'.Γ := e ▸ ⟨x, hx, rfl⟩
  exact ⟨y, hy, by simpa [r] using h⟩

theorem exists_grunwaldWang_cyclic_extension (hp : p ≠ 2) {F : LimitField p} (fx : IsFixedField F.toSubgroup) (real : ∀ g, g * complexConjugation p * g⁻¹ ∈ F)
    (T : Finset ℕ) {ι : Type} [Finite ι] [Nonempty ι] (w : ι → Place p) (hw : ∀ i, (w i).IsFixed ∧ w i ∉ above p T)
    (inj : ∀ i k, ∀ g ∈ F, g • w i = w k → i = k) (Y : ι → Subgroup (𝔾 p))
    (gal : ∀ i, IsGaloisExt ((w i).D ⊓ F.toSubgroup) (Y i)) (deg : ∀ i, (Y i).relIndex ((w i).D ⊓ F.toSubgroup) = p)
    (op : ∀ i, ∃ B : LimitField p, IsFixedField B.toSubgroup ∧ (w i).D ⊓ B.toSubgroup ≤ Y i) :
    ∃ F' : LimitField p, IsGaloisExt F.toSubgroup F'.toSubgroup ∧ F'.toSubgroup.relIndex F.toSubgroup = p ∧
      IsFixedField F'.toSubgroup ∧ (∀ g, g * complexConjugation p * g⁻¹ ∈ F') ∧
      (∀ v ∈ above p T, v.D ⊓ F.toSubgroup ≤ F'.toSubgroup) ∧ ∀ i, (w i).D ⊓ F'.toSubgroup = Y i := by
  choose v cv hg bD _ using fun i => (hw i).1.exists_qPlace
  choose a ha ew using hg
  let A0 : Subgroup GQ := F.toSubgroup.comap (ofAbsGaloisRat p)
  have e0 : ∀ g, g ∈ F ↔ toAbsoluteGalois p g ∈ A0 := fun g => (FixedSeq.ofAbsGaloisRat_mem fx).symm
  have im : ∀ i (H : Subgroup GQ) (K : Subgroup (𝔾 p)), (∀ g, g ∈ K ↔ toAbsoluteGalois p g ∈ H) →
      ((w i).D ⊓ K).map (toAbsoluteGalois p).toMonoidHom = (v i).D ⊓ H := fun i H K e => by
    ext y
    constructor
    · rintro ⟨x, ⟨hx, hk⟩, rfl⟩; exact ⟨(bD i).mapsTo hx, (e x).1 hk⟩
    · rintro ⟨hy, hH⟩
      obtain ⟨x, hx, rfl⟩ := (bD i).surjOn hy
      exact ⟨x, ⟨hx, (e x).2 hH⟩, rfl⟩
  have injD : ∀ i, ∀ x ∈ (w i).D, ∀ y ∈ (w i).D, toAbsoluteGalois p x = toAbsoluteGalois p y → x = y :=
    fun i x hx y hy h => (bD i).injOn hx hy h
  have hYD : ∀ i, Y i ≤ (w i).D := fun i => (gal i).le.trans inf_le_left
  have hX : ∀ i, ((w i).D ⊓ F.toSubgroup).map (toAbsoluteGalois p).toMonoidHom = (v i).D ⊓ A0 := fun i => im i A0 _ e0
  have rel : ∀ i, ((Y i).map (toAbsoluteGalois p).toMonoidHom).relIndex ((v i).D ⊓ A0) = p := by
    intro i
    rw [← hX i]
    refine Eq.trans ?_ (deg i)
    have hFK : (w i).D ⊓ F.toSubgroup ≤ (w i).D := inf_le_left
    have finj : Function.Injective ((toAbsoluteGalois p).toMonoidHom.comp (w i).D.subtype) :=
      fun x y h => Subtype.ext (injD i x x.2 y y.2 h)
    have mY : (Y i).map (toAbsoluteGalois p).toMonoidHom =
        ((Y i).subgroupOf (w i).D).map ((toAbsoluteGalois p).toMonoidHom.comp (w i).D.subtype) := by
      rw [← Subgroup.map_map, Subgroup.subgroupOf_map_subtype, inf_of_le_left (hYD i)]
    have mF : ((w i).D ⊓ F.toSubgroup).map (toAbsoluteGalois p).toMonoidHom =
        (((w i).D ⊓ F.toSubgroup).subgroupOf (w i).D).map ((toAbsoluteGalois p).toMonoidHom.comp (w i).D.subtype) := by
      rw [← Subgroup.map_map, Subgroup.subgroupOf_map_subtype, inf_of_le_left hFK]
    rw [mY, mF, Subgroup.relIndex_map_map_of_injective _ _ finj, Subgroup.relIndex_subgroupOf hFK]
  have nrm : ∀ i, ArtinAllFieldsProofs.TowerStepsGivenCompletions.Nrm ((v i).D ⊓ A0) ((Y i).map (toAbsoluteGalois p).toMonoidHom) := by
    intro i
    rw [← hX i]
    refine ⟨Subgroup.map_mono (gal i).le, ?_⟩
    rintro _ ⟨g, hg, rfl⟩ _ ⟨y, hy, rfl⟩
    exact ⟨_, (gal i).conj_mem g hg y hy, by simp⟩
  have opY : ∀ i, ∃ B : Subgroup GQ, IsOpen (B : Set GQ) ∧ (v i).D ⊓ B ≤ (Y i).map (toAbsoluteGalois p).toMonoidHom := by
    intro i
    obtain ⟨B, fB, hB⟩ := op i
    refine ⟨B.toSubgroup.comap (ofAbsGaloisRat p), FixedSeq.isOpen_comap fB, ?_⟩
    rw [← im i _ B.toSubgroup (fun g => (FixedSeq.ofAbsGaloisRat_mem fB).symm)]
    exact Subgroup.map_mono hB
  have goodX : ArtinAllFieldsProofs.TowerStepsGivenCompletions.Good v A0 A0 (fun i => (v i).D ⊓ A0) := by
    intro i g hg
    refine ⟨1, ⟨one_mem _, one_mem _⟩, fun x hx => ?_⟩
    simp only [mul_one]
    constructor
    · intro h
      have e : g⁻¹ * (g * x * g⁻¹) * g = x := by group
      exact ⟨hx, e ▸ A0.mul_mem (A0.mul_mem (A0.inv_mem hg) h) hg⟩
    · intro h
      exact A0.mul_mem (A0.mul_mem hg h.2) (A0.inv_mem hg)
  have realA0 : ArtinAllFieldsProofs.TowerStepsGivenCompletions.Real A0 := fun σ => by
    have h := (e0 _).1 (real (ofAbsGaloisRat p σ))
    simpa [complexConjugation, map_mul, map_inv, toAbsGaloisRat_ofAbsGaloisRat] using h
  obtain ⟨A', hR, good⟩ := ArtinAllFieldsProofs.TowerStepsGivenCompletions.exists_step (v := v) (A0 := A0) (A := A0)
    (X := fun i => (v i).D ⊓ A0) (Y := fun i => (Y i).map (toAbsoluteGalois p).toMonoidHom) p T ∅
    (fun i h => (hw i).2 ⟨_, h, cv i⟩)
    (fun i k σ hσ e => inj i k (a k * ofAbsGaloisRat p σ * (a i)⁻¹) ((e0 _).2 (by simpa [map_mul, map_inv, ha, toAbsGaloisRat_ofAbsGaloisRat] using hσ)) (by
      have h : ofAbsGaloisRat p σ • Place.ofQ p (v i) = Place.ofQ p (v k) := by
        rw [Place.ofQ, Place.ofQ, ← e]; exact Place.ofSeq_smul (fun _ => σ) fun _ => v i
      rw [ew i, ew k, mul_smul, inv_smul_smul, mul_smul, h]))
    (FixedSeq.isOpen_comap fx) realA0 le_rfl goodX (Fact.out : p.Prime)
    (fun i => ⟨nrm i, Or.inr (rel i)⟩) opY
  let F' : LimitField p := (⟨A', hR.1⟩ : OpenSubgroup GQ).comap (toAbsoluteGalois p).toMonoidHom (map_continuous (toAbsoluteGalois p))
  have e' : ∀ g, g ∈ F' ↔ toAbsoluteGalois p g ∈ A' := fun _ => Iff.rfl
  obtain ⟨gal', prime', split', -⟩ := ArtinAllFieldsProofs.TowerStepsGivenCompletions.isLimitFieldStep_lift hR e0 e'
  have nA' : ∀ g ∈ A0, ∀ x ∈ A', g * x * g⁻¹ ∈ A' := hR.2.2.1.2
  have loc : ∀ i, (w i).D ⊓ F'.toSubgroup = Y i := by
    intro i
    obtain ⟨d, ⟨-, hd0⟩, hd⟩ := good i 1 (one_mem _)
    simp only [one_mul] at hd
    ext z
    constructor
    · rintro ⟨hzD, hzF⟩
      have h1 : d * toAbsoluteGalois p z * d⁻¹ ∈ A' := nA' d hd0 _ ((e' z).1 hzF)
      obtain ⟨y, hy, hyz⟩ := (hd _ ((bD i).mapsTo hzD)).1 h1
      have : y = z := injD i y (hYD i hy) z hzD hyz
      exact this ▸ hy
    · intro hz
      have hzD : z ∈ (w i).D := hYD i hz
      refine ⟨hzD, (e' z).2 ?_⟩
      have h1 := (hd _ ((bD i).mapsTo hzD)).2 ⟨z, hz, rfl⟩
      have h2 := nA' d⁻¹ (A0.inv_mem hd0) _ h1
      have e : d⁻¹ * (d * toAbsoluteGalois p z * d⁻¹) * d⁻¹⁻¹ = toAbsoluteGalois p z := by group
      exact e ▸ h2
  obtain ⟨i0⟩ := ‹Nonempty ι›
  have hdiv : p ∣ F'.toSubgroup.relIndex F.toSubgroup := by
    have hKF : (w i0).D ⊓ F.toSubgroup ≤ F.toSubgroup := inf_le_right
    have e1 : p = F'.toSubgroup.relIndex ((w i0).D ⊓ F.toSubgroup) := by
      refine (deg i0).symm.trans ?_
      rw [← loc i0, ← Subgroup.inf_relIndex_right F'.toSubgroup]
      congr 1
      ext x
      exact ⟨fun ⟨hD, hF'⟩ => ⟨hF', hD, gal'.le hF'⟩, fun ⟨hF', hD, _⟩ => ⟨hD, hF'⟩⟩
    have : (F'.toSubgroup.subgroupOf F.toSubgroup).Normal :=
      ⟨fun n hn g => by
        rw [Subgroup.mem_subgroupOf] at hn ⊢
        simpa using gal'.conj_mem g g.2 n hn⟩
    have h2 : F'.toSubgroup.relIndex ((w i0).D ⊓ F.toSubgroup) ∣ F'.toSubgroup.relIndex F.toSubgroup := by
      rw [← Subgroup.relIndex_subgroupOf hKF]
      exact Subgroup.relIndex_dvd_index_of_normal _ _
    exact (dvd_of_eq e1).trans h2
  refine ⟨F', gal', ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) prime').1 hdiv).symm,
    fun g hg => (e' g).2 (by rw [hg]; exact one_mem _), fun g => (e' _).2 ?_, fun w hw => split' w hw, loc⟩
  rw [map_mul, map_mul, map_inv, complexConjugation, toAbsGaloisRat_ofAbsGaloisRat]
  exact hR.2.1 _


end ArtinAllFields.EF.LocalAtP.AuxiliaryFields.GrunwaldWang₂
