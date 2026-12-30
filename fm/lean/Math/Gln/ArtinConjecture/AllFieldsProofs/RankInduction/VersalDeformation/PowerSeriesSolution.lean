import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.VersalDeformation.Defs
import Gln.ArtinConjecture.AllFields.GaloisPoints.LargeLevels
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.DomainFamilies
import Gln.ArtinConjecture.AllFieldsProofs.Selmer.CayleyHamiltonChart.Chart
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.EventuallyVersal
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal IsLocalRing
open ArtinAllFields.EF.RankInduction₂ (WildPrime TamePrime far)
variable {p : ℕ} [Fact p.Prime] {E₁ : ImagQuad p} {F : Fld E₁} {n : ℕ} {E : PField p}

theorem exists_isSol_of_isHub {D : Setting p} {j : ℕ} {y : Arc p n} {A : D.Cls} (S₀ : A.Level) {S : D.K.Lev} (hS : S₀.1 ≤ S)
    (hj : 0 < j) (hy : IsFirstOrderSurjectiveSolution D S₀.1.set j ⊥ y) (L : Dom E) (c : Cmp D.K n L) (hc : ∀ v, IsLift (c v)) :
    ∃ ι : L →+* Kb p, IsLocalHom ι ∧ (∀ a ∈ maximalIdeal L, ι a = 0) ∧
      ∃ P : Sol D.K n (Kb p), IsSol S P ∧ P.c = cmpMap ι c ∧ (∀ g, P.x g = yb y g) ∧
        ∀ v : TamePrime D.K, y (tau v.1) = 1 → P.η v = 0 := by
  classical
  let φ : PowerSeries (ZMod p) →+* Kb p := PowerSeries.map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)))
  have : IsLocalHom φ := ⟨fun a ha => by
    rw [PowerSeries.isUnit_iff_constantCoeff] at ha ⊢
    rw [← isUnit_map_iff (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)))]
    rwa [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply] at ha⟩
  have : ArtinSoluble.CA.IsCNL (Kb p) := ⟨⟩
  have : ArtinSoluble.CA.IsCNL (PowerSeries (ZMod p)) := ⟨⟩
  have hb : ((⊥ : Ideal (PowerSeries (ZMod p))) • (⊤ : Submodule (PowerSeries (ZMod p)) (Mat n (PowerSeries (ZMod p))))) = ⊥ :=
    Submodule.bot_smul _
  have cong1 : ∀ {a b : Mat n (PowerSeries (ZMod p))},
      Cong ((⊥ : Ideal (PowerSeries (ZMod p))) • ⊤) a b → a = b := by
    rintro a b ⟨e, he, rfl⟩
    rw [hb, Submodule.mem_bot] at he
    simp [he]
  have hK : ∀ g : D.K.G, (g : 𝔾 p) ∈ D.k := fun g => D.K_le_k g.2
  have : CharP (ResidueField L) p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 (by
    rw [← map_natCast (residue L), residue_eq_zero_iff]
    exact L.p_nonunit)
  let _ : Algebra (ZMod p) (ResidueField L) := ZMod.algebra _ p
  let σ : ResidueField L →+* AlgebraicClosure (ZMod p) :=
    (IsAlgClosed.lift (M := AlgebraicClosure (ZMod p)) : ResidueField L →ₐ[ZMod p] AlgebraicClosure (ZMod p)).toRingHom
  let ι : L →+* Kb p := (PowerSeries.C.comp σ).comp (residue L)
  have hι : ∀ a ∈ maximalIdeal L, ι a = 0 := fun a ha => by simp [ι, (residue_eq_zero_iff a).2 ha]
  have hιloc : IsLocalHom ι := ⟨fun a ha => by
    by_contra h
    exact not_isUnit_zero (hι a h ▸ ha)⟩
  have hc1 : ∀ v g, (c v g).map ι = 1 := fun v g => by
    have h0 : (c v g - 1).map ι = 0 := Matrix.ext fun i k => hι _ ((hc v).res g i k)
    rwa [Matrix.map_sub ι (map_sub ι), Matrix.map_one ι (map_zero ι) (map_one ι), sub_eq_zero] at h0
  have hcont : IsCont (PowerSeries (ZMod p)) (fun g : D.K.G => y g) := by
    obtain ⟨N, hN, hm, hev⟩ := hy.cont
    let emb : D.K.G → D.k.toSubgroup := fun g => ⟨g.1, hK g⟩
    have he : Continuous emb := continuous_subtype_val.subtype_mk _
    exact ⟨N, hN, fun g => hm (emb g), fun k g => (he.tendsto g).eventually (hev k (emb g))⟩
  have hrep : IsLift (fun g : D.K.G => y g) :=
    ⟨fun g h => cong1 (hy.mul g (hK g) h (hK h)), hcont, fun g => hy.res g (hK g)⟩
  have hrep' : IsLift (fun g : D.K.G => yb y g) := hrep.map φ inferInstance
  have hone : ∀ v : WildPrime D.K, IsLift (fun _ : Dec v.1 => (1 : Mat n (Kb p))) := fun v =>
    ⟨fun _ _ => (one_mul 1).symm, ⟨Submodule.span (Kb p) {1}, Submodule.fg_span_singleton _,
      fun _ => Submodule.mem_span_singleton_self _, fun _ _ => Filter.Eventually.of_forall fun _ => by simp⟩,
      fun _ i k => by simp⟩
  have hset : S₀.1.set ⊆ S.set := hS
  have hoff : ∀ w ∉ S.set, ∀ g : D.K.G, (g : 𝔾 p) ∈ w.I → y g = 1 :=
    fun w hw g hg => cong1 (hy.unr w (fun h => hw (hset h)) g hg (hK g))
  have hch : ∀ v : TamePrime D.K, ∃ η : Fin (n + 1) → Kb p,
      yb y (tau v.1) = 1 + ∑ i, η i • (yb y (frob v.1) - 1) ^ i.1 ∧
      (∀ i, ¬ IsUnit (η i)) ∧ (v.1 ∉ S.primes → η = 0) ∧ (y (tau v.1) = 1 → η = 0) := by
    intro v
    have htau := (isTau_tau v.2).1
    by_cases h1 : y (tau v.1) = 1
    · refine ⟨0, ?_, fun i => not_isUnit_zero, fun _ => rfl, fun _ => rfl⟩
      simp [yb, h1]
    have hv : v.1.place ∈ S₀.1.set := by
      by_contra h
      exact h1 (cong1 (hy.unr _ h _ htau.1.1 (hK _)))
    have hv' : v.1 ∈ S.primes := (Fld.Lev.mem_primes S).2 (hset hv)
    have hA : v.1.place ∈ A.set := (S₀.2.mem _ hv).resolve_left v.2
    have hle : v.1.place.D ≤ D.K.G := (A.split _ hA).trans D.Γ_le_K
    have hle' : v.1.place.D ≤ D.k.toSubgroup := hle.trans D.K_le_k
    have hfrob := isFrob_frob v.1
    have hdeg : Place.resDeg D.k.toSubgroup v.1.place = Place.resDeg D.K.G v.1.place := by
      unfold Place.resDeg
      rw [inf_eq_left.2 hle, inf_eq_left.2 hle']
    have hq : (⟨v.1.place, (tau v.1 : 𝔾 p), (frob v.1 : 𝔾 p)⟩ : Marked p).IsOver D.k.toSubgroup := by
      refine ⟨A.moving _ hA, ⟨⟨htau.1.1, hK _⟩, fun σ hσ => htau.2 σ ⟨hσ.1, hle (Place.I_le_D _ hσ.1)⟩⟩, hK _, ?_⟩
      rw [hdeg]
      exact hfrob.2
    obtain ⟨e, he, hee⟩ := hy.chart _ hv hq
    obtain ⟨a, rfl⟩ := ArtinAllFieldsProofs.CayleyHamiltonChart.exists_chart he
    refine ⟨fun i => φ (PowerSeries.X ^ j * a i), ?_, fun i h => ?_, fun h => absurd hv' h, fun h => absurd h h1⟩
    · have := congrArg φ.mapMatrix (cong1 hee)
      simp only [map_add, map_one, map_sum] at this
      refine this.trans (congrArg (1 + ·) (Finset.sum_congr rfl fun i _ => ?_))
      rw [RingHom.mapMatrix_apply, Matrix.map_smul' φ _ _ (map_mul φ), ← RingHom.mapMatrix_apply, map_pow, map_sub, map_one]
      rfl
    · have hu := PowerSeries.isUnit_constantCoeff _ (IsUnit.of_map φ _ h)
      simp [hj.ne'] at hu
  choose η hη using hch
  refine ⟨ι, hιloc, hι, ⟨fun g => yb y g, η, fun _ => 1, cmpMap ι c⟩, ⟨hrep', ?_, ?_, fun v => (hη v).1, fun v => (hη v).2.1,
    fun v => (hη v).2.2.1, fun _ i k => by simp, ?_⟩, rfl, fun _ => rfl, fun v => (hη v).2.2.2⟩
  · intro v
    have : cmpMap ι c v = fun _ => 1 := funext fun g => hc1 v g
    show IsLift (cmpMap ι c v)
    rw [this]
    exact hone v
  · rintro g ⟨w, hw, hg⟩
    show yb y g = 1
    simp [yb, hoff w hw g hg]
  · intro v g
    show yb y g * 1 = 1 * cmpMap ι c v g
    have : y (g : 𝔾 p) = 1 := hy.wild _ v.2 _ g.2 (hK g)
    simp [yb, cmpMap, hc1, this]


end ArtinAllFieldsProofs.EventuallyVersal
