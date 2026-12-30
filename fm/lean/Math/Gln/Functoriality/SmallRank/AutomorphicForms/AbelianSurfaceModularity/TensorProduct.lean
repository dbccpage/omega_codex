import Gln.Functoriality.SmallRank.GaloisRepresentations.AbelianSurfaces.Defs
import Gln.Functoriality.SmallRank.Assembly.SolubleTransfers.SolubleRadical
import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.SolubleDescent
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.SatakeFrobeniusTraces
import Gln.Functoriality.SmallRank.GaloisRepresentations.SolubleArtin.ArtinFormalism
import Gln.Functoriality.SmallRank.Assembly.SolubleTransfers.StatementComparison
import Gln.Functoriality.SmallRank.GaloisRepresentations.ModularityWeightTwo.CompatibleSystems
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.TraceNormFormulas
import Gln.Functoriality.SmallRank.EllipticCurves.ComplexMultiplication.ReductionToOnePrime
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.ReciprocityStatements
import Gln.Functoriality.SmallRank.EllipticCurves.RealJInvariant.WeierstrassTwists
section
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial NumberField Filter
open EllipticTateModule (IsQuadraticExtensionFld normOfPlaceUnder)
open scoped Classical Matrix
noncomputable section
namespace AbelianSurfaceModularity.IsobaricTensorProduct
variable {k : Fld} [NumberField k]
theorem tw (h : TR k ∨ IsCMSubfield₂ k) : ∃ (F : Type) (_ : Field F) (_ : NumberField F) (_ : IsTotallyReal F) (_ : Algebra F k),
    SolubleTowers.IsTower F k := by
  rcases h with h | ⟨F, hF, q, -⟩
  · exact ⟨k, inferInstance, inferInstance, h.2, inferInstance, SolubleTowers.H.SolubleStatementLemmas.tower k⟩
  · have : NumberField F := { to_finiteDimensional := hF.1 }
    let _ : Algebra F k := (IntermediateField.inclusion q.le).toRingHom.toAlgebra
    have two : Module.finrank F k = 2 := (WeilDeligneTheory.F.index_Gal q.le).symm.trans (TotallyRealModularity.StableLatticeIwasawa.relIndex_gal_eq_two q)
    have : Algebra.IsQuadraticExtension F k := ⟨two⟩
    exact ⟨F, inferInstance, inferInstance, hF.2, inferInstance, SolubleTowers.TowerEquivalences.one inferInstance (two ▸ Nat.prime_two)⟩
theorem tens (h : TR k ∨ IsCMSubfield₂ k) (f f' : RamanujanSelberg.Form k) (hf : f'.IsTemperedAtAlmostAllPlaces) : ∃ S : RamanujanSelberg.RealIsobaricSum k, S.rank = f.n * f'.n ∧ S.Unitary ∧
    ∀ w a a', RamanujanSelberg.Sat w f.φ a → RamanujanSelberg.Sat w f'.φ a' → S.HasIsobaricSatakeParameters w (a.bind fun z => a'.map (z * ·)) := by
  obtain ⟨F, _, _, _, _, t⟩ := tw h
  obtain ⟨S, h1, -, h3⟩ := (SolubleTowers.towers F k t).1 f f'
  obtain ⟨u, v, -⟩ := h3 (Or.inr hf)
  exact ⟨S, h1, u, v⟩
theorem sat_iff {S : RamanujanSelberg.RealIsobaricSum k} (u : S.Unitary) (v : RamanujanSelberg.Pl k) (a : Multiset ℂ) :
    S.HasIsobaricSatakeParameters v a ↔ ∃ b : Fin S.r → Multiset ℂ, (∀ i, RamanujanSelberg.Sat v (S.f i).φ (b i)) ∧ a = ∑ i, b i := by
  have e : ∀ (i : Fin S.r) (c : Multiset ℂ), c.map (fun z : ℂ => z * (RamanujanSelberg.q v ^ (-S.x i) : ℝ)) = c := fun i c => by
    rw [u i]; simp
  simp only [RamanujanSelberg.RealIsobaricSum.HasIsobaricSatakeParameters, e]
def uni {J : Type} [Fintype J] (T : J → RamanujanSelberg.RealIsobaricSum k) : RamanujanSelberg.RealIsobaricSum k where
  r := Fintype.card (Σ i, Fin (T i).r)
  f t := (T ((Fintype.equivFin _).symm t).1).f ((Fintype.equivFin _).symm t).2
  x _ := 0
theorem uni_rank {J : Type} [Fintype J] (T : J → RamanujanSelberg.RealIsobaricSum k) : (uni T).rank = ∑ i, (T i).rank := by
  exact ((Fintype.equivFin (Σ i, Fin (T i).r)).symm.sum_comp fun s => ((T s.1).f s.2).n).trans (Fintype.sum_sigma ..)
theorem uni_sat {J : Type} [Fintype J] {T : J → RamanujanSelberg.RealIsobaricSum k} (u : ∀ i, (T i).Unitary) (v : RamanujanSelberg.Pl k) (a : J → Multiset ℂ)
    (h : ∀ i, (T i).HasIsobaricSatakeParameters v (a i)) : (uni T).HasIsobaricSatakeParameters v (∑ i, a i) := by
  simp only [fun i => sat_iff (u i) v (a i)] at h
  choose b hb hab using h
  refine (sat_iff (S := uni T) (fun _ => rfl) v _).2 ⟨fun t => b _ ((Fintype.equivFin _).symm t).2, fun t => hb _ _, ?_⟩
  exact (Finset.sum_congr rfl fun i _ => hab i).trans ((Fintype.sum_sigma fun s : (Σ i, Fin (T i).r) => b s.1 s.2).symm.trans
    ((Fintype.equivFin (Σ i, Fin (T i).r)).symm.sum_comp fun s => b s.1 s.2).symm)
def productMultiset (a b : Multiset ℂ) : Multiset ℂ := a.bind fun z => b.map (z * ·)
def productMultisetLeftHom (b : Multiset ℂ) : Multiset ℂ →+ Multiset ℂ where
  toFun a := productMultiset a b
  map_zero' := Multiset.zero_bind _
  map_add' _ _ := Multiset.add_bind _ _ _
def productMultisetRightHom (a : Multiset ℂ) : Multiset ℂ →+ Multiset ℂ where
  toFun b := productMultiset a b
  map_zero' := by simp [productMultiset]
  map_add' _ _ := by simp [productMultiset, Multiset.bind_add]
theorem productMultiset_sum_sum {J J' : Type} [Fintype J] [Fintype J'] (b : J → Multiset ℂ) (c : J' → Multiset ℂ) :
    productMultiset (∑ i, b i) (∑ j, c j) = ∑ p : J × J', productMultiset (b p.1) (c p.2) := by
  rw [Fintype.sum_prod_type]
  exact (map_sum (productMultisetLeftHom _) b _).trans (Finset.sum_congr rfl fun i _ => map_sum (productMultisetRightHom (b i)) c _)
theorem productMultiset_map_mul (a b : Multiset ℂ) (c d : ℂ) : productMultiset (a.map (c * ·)) (b.map (d * ·)) = (productMultiset a b).map (c * d * ·) := by
  simp only [productMultiset, Multiset.map_bind, Multiset.bind_map, Multiset.map_map, Function.comp_def]
  congr 1; funext z; congr 1; funext y; ring
theorem sum_pow_ten_eq_mul (a b : Multiset ℂ) (m : ℕ) :
    ((productMultiset a b).map (· ^ m)).sum = (a.map (· ^ m)).sum * (b.map (· ^ m)).sum := by
  simp only [productMultiset, Multiset.map_bind, Multiset.sum_bind, Multiset.map_map, Function.comp_def, mul_pow,
    Multiset.sum_map_mul_left, Multiset.sum_map_mul_right]
end AbelianSurfaceModularity.IsobaricTensorProduct
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial NumberField Filter
open EllipticTateModule (IsQuadraticExtensionFld normOfPlaceUnder)
open scoped Classical Matrix
noncomputable section
namespace AbelianSurfaceModularity.IsobaricTensorProduct
variable {l n : ℕ} [Fact l.Prime] {k : Fld} {H : Subgroup G} {r : Rep n (Ql l)} {g : G}
def cm (ι : Ql l ≃+* ℂ) (r : Rep n (Ql l)) (g : G) : Matrix (Fin n) (Fin n) ℂ := (r g).val.map ι.toRingHom
theorem hom_one (h : IsHom H r) : r 1 = 1 := by
  have := h 1 H.one_mem 1 H.one_mem
  rw [mul_one] at this
  exact mul_eq_left.1 this.symm
theorem hom_pow (h : IsHom H r) (hg : g ∈ H) (m : ℕ) : r (g ^ m) = r g ^ m := by
  induction m with
  | zero => simpa using hom_one h
  | succ m ih => rw [pow_succ, h _ (H.pow_mem hg m) _ hg, ih, pow_succ]
theorem tr_cm (ι : Ql l ≃+* ℂ) (h : IsHom H r) (hg : g ∈ H) (m : ℕ) : ((cm ι r g) ^ m).trace = ι (r (g ^ m)).val.trace := by
  rw [hom_pow h hg, Units.val_pow_eq_pow_val, cm]
  have e := (map_pow ι.toRingHom.mapMatrix (r g).val m).symm
  rw [RingHom.mapMatrix_apply] at e
  rw [e]
  simp [Matrix.trace, map_sum]
theorem roots_charpoly_map_complex (ι : Ql l ≃+* ℂ) (r : Rep n (Ql l)) (g : G) :
    ((r g).val.charpoly.map ι.toRingHom).roots = (cm ι r g).charpoly.roots := by
  rw [cm, Matrix.charpoly_map]
theorem exists_root_charpoly_of_mem_roots_map (ι : Ql l ≃+* ℂ) {z : ℂ} (h : z ∈ ((r g).val.charpoly.map ι.toRingHom).roots) :
    ∃ y ∈ (r g).val.charpoly.roots, ι y = z := by
  refine ⟨ι.symm z, ?_, ι.apply_symm_apply z⟩
  have e := (Polynomial.mem_roots'.1 h).2
  rw [Polynomial.mem_roots', Polynomial.IsRoot.def]
  refine ⟨(Matrix.charpoly_monic _).ne_zero, ι.injective ?_⟩
  rw [Polynomial.IsRoot.def, Polynomial.eval_map] at e
  have := Polynomial.eval₂_at_apply (p := (r g).val.charpoly) ι.toRingHom (ι.symm z)
  simp only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, RingEquiv.apply_symm_apply] at this e
  rw [map_zero, ← this, e]
variable [NumberField k]
theorem temp {w : ℕ} {ι : Ql l ≃+* ℂ} (hW : IsPureOfWeight₅ w k r) {S : RamanujanSelberg.RealIsobaricSum k} (u : S.Unitary) {B : Finset ℕ}
    (hS : ∀ P hP, Off B P → ∀ φ, IsFrob k P φ → ∃ a, S.HasIsobaricSatakeParameters (TotallyRealModularity.pl k P hP) a ∧
      a.map (fun z : ℂ => ((√(normOfPlaceUnder k P) : ℝ) : ℂ) ^ w * z) = ((r φ).val.charpoly.map ι.toRingHom).roots) (j : Fin S.r) :
    (S.f j).IsTemperedAtAlmostAllPlaces := by
  obtain ⟨C, hC⟩ := hW
  refine LocalLanglandsCorrespondence.pg.ev_of_off (k := k) (B := B ∪ C) (Q := fun v => ∃ a, RamanujanSelberg.Sat v (S.f j).φ a ∧ ∀ z ∈ a, ‖z‖ = 1) fun P hP o => ?_
  have : P.IsMaximal := hP
  obtain ⟨φ, hφ⟩ := WeilDeligneTheory.ex_frob k P
  obtain ⟨a, hs, e⟩ := hS P hP (fun p m => o p (Finset.mem_union_left _ m)) φ hφ
  obtain ⟨b, hb, rfl⟩ := (sat_iff u _ _).1 hs
  refine ⟨b j, hb j, fun z hz => ?_⟩
  have h1 := e ▸ Multiset.mem_map_of_mem (fun z : ℂ => ((√(normOfPlaceUnder k P) : ℝ) : ℂ) ^ w * z)
    (Multiset.mem_sum.2 ⟨j, Finset.mem_univ _, hz⟩ : z ∈ ∑ i, b i)
  obtain ⟨y, hy, ey⟩ := exists_root_charpoly_of_mem_roots_map ι h1
  have h2 := hC P hP (fun p m => o p (Finset.mem_union_right _ m)) φ hφ y hy ι
  have q0 : 0 < √(normOfPlaceUnder k P : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast EllipticTateModule.UnitaryHeckeCharacterCM.CyclicExtensionFrobenius.q_pos k P hP)
  rw [ey, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg q0.le] at h2
  exact mul_left_cancel₀ (pow_pos q0 w).ne' (h2.trans (mul_one _).symm)
end AbelianSurfaceModularity.IsobaricTensorProduct
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial NumberField Filter IntermediateField
open EllipticTateModule (IsQuadraticExtensionFld normOfPlaceUnder IsOpenKernelHom)
open scoped Classical Matrix
noncomputable section
namespace AbelianSurfaceModularity.IsobaricTensorProduct
section
variable (k : Fld) [NumberField k]
instance : IsAlgClosure k Qb := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) k⟩
def tau : Qb ≃ₐ[k] AlgebraicClosure k := IsAlgClosure.equiv k Qb (AlgebraicClosure k)
def gE : (AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) ≃* Gal k :=
  (tau k).symm.autCongr.trans (IntermediateField.fixingSubgroupEquiv k).symm
theorem gE_apply (s : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) (z : Qb) :
    (gE k s : G) z = (tau k).symm (s (tau k z)) := rfl
def th : Zb ≃+* 𝓞 (AlgebraicClosure k) := RingOfIntegers.mapRingEquiv (tau k).toRingEquiv
theorem th_smul (s : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) (x : Zb) : th k ((gE k s : G) • x) = s • th k x := by
  apply RingOfIntegers.ext
  show tau k ((gE k s : G) x.1) = s (tau k x.1)
  rw [gE_apply, AlgEquiv.apply_symm_apply]
theorem th_symm_alg (y : 𝓞 k) : (th k).symm (algebraMap (𝓞 k) (𝓞 (AlgebraicClosure k)) y) = algebraMap (𝓞 k) Zb y := by
  apply RingOfIntegers.ext
  exact (tau k).symm.commutes (y : k)
def pP (P : Ideal Zb) : Ideal (𝓞 (AlgebraicClosure k)) := P.comap (th k).symm
theorem map_mem_primeTransport_iff (P : Ideal Zb) (x : Zb) : th k x ∈ pP k P ↔ x ∈ P := by
  simp [pP]
theorem under_primeTransport (P : Ideal Zb) : (pP k P).under (𝓞 k) = P.under (𝓞 k) := by
  ext y
  simp only [Ideal.under_def, pP, Ideal.mem_comap, th_symm_alg]
end
section
variable {k : Fld} [NumberField k] {l n : ℕ} [Fact l.Prime] (ι : Ql l ≃+* ℂ) {r : Rep n (Ql l)}
def rh (h : IsHom (Gal k) r) : (AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) →* GL (Fin n) ℂ :=
  MonoidHom.mk' (fun s => Matrix.GeneralLinearGroup.map ι.toRingHom (r (gE k s : G))) fun s t => by
    rw [map_mul, Subgroup.coe_mul, h _ (gE k s).2 _ (gE k t).2, map_mul]
theorem rh_val_eq_cm_gE (h : IsHom (Gal k) r) (s) : (rh ι h s).val = cm ι r (gE k s : G) := rfl
theorem continuous_complexRep_of_openKernel (hz : IsOpenKernelHom (Gal k) r) : Continuous (rh ι hz.1) := by
  obtain ⟨h, N, fN, hN⟩ := hz
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ N
  have eN : N = ℚ⟮(α : Qb)⟯ := by
    have h1 : (ℚ⟮α⟯).map N.val = ℚ⟮(α : Qb)⟯ := (IntermediateField.adjoin_map ℚ {α} N.val).trans (by rw [Set.image_singleton]; rfl)
    have h2 : (⊤ : IntermediateField ℚ N).map N.val = N := le_antisymm
      (fun x hx => by obtain ⟨y, -, rfl⟩ := hx; exact y.2) (fun x hx => Exists.intro (⟨x, hx⟩ : N) ⟨trivial, rfl⟩)
    exact h2.symm.trans ((congrArg _ hα).symm.trans h1)
  have fd : FiniteDimensional k k⟮tau k α⟯ := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
  have ho := IntermediateField.fixingSubgroup_isOpen (k⟮tau k α⟯)
  refine continuous_of_continuousAt_one _ ?_
  have e : (fun _ => (1 : GL (Fin n) ℂ)) =ᶠ[nhds 1] rh ι h := Filter.eventually_of_mem (ho.mem_nhds (one_mem _)) fun s hs => by
    have h1 : s (tau k α) = tau k α := hs ⟨_, IntermediateField.mem_adjoin_simple_self k _⟩
    have h2 : (gE k s : G) α = α := by rw [gE_apply, h1, AlgEquiv.symm_apply_apply]
    have h3 := hN _ ⟨(gE k s).2, eN ▸ TotallyRealModularity.WeierstrassTwists.fix_gal h2⟩
    show 1 = Matrix.GeneralLinearGroup.map ι.toRingHom (r (gE k s : G))
    rw [h3, map_one]
  exact continuousAt_const.congr e
theorem isIrreducible_rep_rh (h : IsHom (Gal k) r) (hn : 0 < n) (hI : Irr (Gal k) r) : (ArtinSatoTate.rep (rh ι h)).IsIrreducible := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hnt : Nontrivial (Subrepresentation (ArtinSatoTate.rep (rh ι h))) := ⟨⊥, ⊤, fun e => by
    have h1 : (⊥ : Submodule ℂ (Fin n → ℂ)) = ⊤ := congrArg Subrepresentation.toSubmodule e
    exact not_subsingleton (Fin n → ℂ) ((Submodule.subsingleton_iff ℂ).1 (subsingleton_of_bot_eq_top h1))⟩
  refine { eq_bot_or_eq_top := fun U => ?_ }
  let V : Submodule (Ql l) (Fin n → Ql l) :=
    { carrier := {v | (fun i => ι (v i)) ∈ U.toSubmodule}
      add_mem' := fun {a b} ha hb => by
        have e : (fun i => ι ((a + b) i)) = (fun i => ι (a i)) + fun i => ι (b i) := funext fun i => map_add ι _ _
        show (fun i => ι ((a + b) i)) ∈ U.toSubmodule
        rw [e]; exact U.toSubmodule.add_mem ha hb
      zero_mem' := by
        have e : (fun i => ι ((0 : Fin n → Ql l) i)) = 0 := funext fun i => map_zero ι
        show (fun i => ι ((0 : Fin n → Ql l) i)) ∈ U.toSubmodule
        rw [e]; exact U.toSubmodule.zero_mem
      smul_mem' := fun c v hv => by
        have e : (fun i => ι ((c • v) i)) = ι c • fun i => ι (v i) := funext fun i => map_mul ι _ _
        show (fun i => ι ((c • v) i)) ∈ U.toSubmodule
        rw [e]; exact U.toSubmodule.smul_mem (ι c) hv }
  have mV : ∀ x : Fin n → ℂ, x ∈ U.toSubmodule ↔ (fun i => ι.symm (x i)) ∈ V := fun x => by
    show _ ↔ (fun i => ι (ι.symm (x i))) ∈ U.toSubmodule
    simp
  have inv : ∀ g ∈ Gal k, ∀ v ∈ V, (r g).val *ᵥ v ∈ V := fun g hg v hv => by
    have := U.apply_mem_toSubmodule ((gE k).symm ⟨g, hg⟩) hv
    have e : ArtinSatoTate.rep (rh ι h) ((gE k).symm ⟨g, hg⟩) (fun i => ι (v i)) = fun i => ι (((r g).val *ᵥ v) i) := by
      funext i
      have := RingHom.map_mulVec ι.toRingHom (r g).val v i
      have e1 : (rh ι h ((gE k).symm ⟨g, hg⟩)).val = cm ι r g := by rw [rh_val_eq_cm_gE, MulEquiv.apply_symm_apply]
      show ((rh ι h ((gE k).symm ⟨g, hg⟩)).val *ᵥ (fun i => ι (v i))) i = _
      rw [e1]; exact this.symm
    rw [e] at this
    exact this
  rcases hI V inv with e | e
  · refine Or.inl (Subrepresentation.toSubmodule_injective (eq_bot_iff.2 fun x hx => ?_))
    have h0 := (mV x).1 hx
    rw [e, Submodule.mem_bot] at h0
    refine (Submodule.mem_bot ℂ).2 (funext fun i => ?_)
    have := congrFun h0 i
    simpa using this
  · refine Or.inr (Subrepresentation.toSubmodule_injective (eq_top_iff.2 fun x _ => (mV x).2 ?_))
    rw [e]; trivial
theorem isSolvable_range_rh (h : IsHom (Gal k) r) (hs : Group.IsSolvable (Subgroup.closure (r '' (Gal k : Set G)))) :
    Group.IsSolvable (rh ι h).range := by
  let m := Matrix.GeneralLinearGroup.map (n := Fin n) ι.toRingHom
  have h1 : Group.IsSolvable ((Subgroup.closure (r '' (Gal k : Set G))).map m) :=
    Group.isSolvable_of_surjective (m.subgroupMap_surjective _)
  have hle : (rh ι h).range ≤ (Subgroup.closure (r '' (Gal k : Set G))).map m := by
    rintro _ ⟨s, rfl⟩
    exact ⟨_, Subgroup.subset_closure ⟨_, (gE k s).2, rfl⟩, rfl⟩
  exact Group.isSolvable_of_isSolvable_injective (Subgroup.inclusion_injective hle)
end
end AbelianSurfaceModularity.IsobaricTensorProduct
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial NumberField Filter
open EllipticTateModule (IsQuadraticExtensionFld normOfPlaceUnder IsOpenKernelHom)
open scoped Classical Matrix
noncomputable section
namespace AbelianSurfaceModularity
open IsobaricTensorProduct
theorem mt : T.TensorProductModularity := by
  intro l n n' n'' _ ι w w' k _ r r' r'' hk h h' h'' hW hT ⟨S', u', k', B', m'⟩ ⟨S'', u'', k'', B'', m''⟩
  choose T hr hu hs using fun p : Fin S'.r × Fin S''.r => tens hk (S'.f p.1) (S''.f p.2) (temp hW u'' m'' p.2)
  have hn : n = n' * n'' := by
    have := congrArg ι (hT 1 (one_mem _))
    rw [hom_one h, hom_one h', hom_one h''] at this
    simp only [Units.val_one, Matrix.trace_one, Fintype.card_fin, map_natCast, map_mul] at this
    exact_mod_cast this
  refine ⟨uni T, fun _ => rfl, ?_, B' ∪ B'', fun P hP o φ hφ => ?_⟩
  · rw [uni_rank, hn, ← k', ← k'']
    simp only [hr]
    rw [Fintype.sum_prod_type]
    simp only [RamanujanSelberg.RealIsobaricSum.rank]
    rw [Finset.sum_mul_sum]
  · obtain ⟨a', s', e'⟩ := m' P hP (fun p m => o p (Finset.mem_union_left _ m)) φ hφ
    obtain ⟨a'', s'', e''⟩ := m'' P hP (fun p m => o p (Finset.mem_union_right _ m)) φ hφ
    obtain ⟨b', hb', rfl⟩ := (sat_iff u' _ _).1 s'
    obtain ⟨b'', hb'', rfl⟩ := (sat_iff u'' _ _).1 s''
    refine ⟨productMultiset (∑ i, b' i) (∑ j, b'' j), ?_, ?_⟩
    · rw [productMultiset_sum_sum]
      exact uni_sat hu _ _ fun p => hs p _ _ _ (hb' p.1) (hb'' p.2)
    · have c := productMultiset_map_mul (∑ i, b' i) (∑ j, b'' j) (((√(normOfPlaceUnder k P) : ℝ) : ℂ) ^ w) (((√(normOfPlaceUnder k P) : ℝ) : ℂ) ^ w')
      rw [e', e'', ← pow_add, roots_charpoly_map_complex, roots_charpoly_map_complex] at c
      rw [← c, roots_charpoly_map_complex]
      refine AutomorphicRepresentationsGL.psum_inj fun m => ?_
      rw [sum_pow_ten_eq_mul, ← AutomorphicRepresentationsGL.tr_pow, ← AutomorphicRepresentationsGL.tr_pow, ← AutomorphicRepresentationsGL.tr_pow, tr_cm ι h hφ.1, tr_cm ι h' hφ.1, tr_cm ι h'' hφ.1,
        hT _ (pow_mem hφ.1 m), map_mul]
theorem ma : T.SolubleArtinModularity := by
  intro l n _ ι k _ r hk hn hz hI hs
  obtain ⟨F, _, _, _, _, t⟩ := tw hk
  obtain ⟨-, -, hA⟩ := SolubleTowers.towers F k t
  obtain ⟨⟨f, fn, fs, -⟩, -⟩ := hA n (rh ι hz.1) (continuous_complexRep_of_openKernel ι hz) (isIrreducible_rep_rh ι hz.1 hn hI) (isSolvable_range_rh ι hz.1 hs)
  obtain ⟨h, N, fN, hN⟩ := hz
  obtain ⟨B, hB⟩ := SolubleTowers.FrobeniusMatching.unram N fN
  refine ⟨⟨1, fun _ => f, fun _ => 0⟩, fun _ => rfl, by simp [RamanujanSelberg.RealIsobaricSum.rank, fn], B, fun P hP o φ hφ => ?_⟩
  have eσ : (gE k ((gE k).symm ⟨φ, hφ.1⟩) : G) = φ := by rw [MulEquiv.apply_symm_apply]
  have ov : (TotallyRealModularity.pl k P hP).asIdeal = P.under (𝓞 k) := (PolarisedDeformation.pt k P hP).ov
  have hp : (pP k P).IsPrime := Ideal.comap_isPrime _ _ (H := hP.isPrime)
  have hsat := fs (TotallyRealModularity.pl k P hP) (pP k P) ((gE k).symm ⟨φ, hφ.1⟩) hp ((under_primeTransport k P).trans ov.symm)
    (fun s hs => ?_) (fun x => ?_)
  · refine ⟨(rh ι h ((gE k).symm ⟨φ, hφ.1⟩)).val.charpoly.roots, (sat_iff (fun _ => rfl) _ _).2
      ⟨fun _ => (rh ι h ((gE k).symm ⟨φ, hφ.1⟩)).val.charpoly.roots, fun _ => hsat,
      (Fin.sum_univ_one (M := Multiset ℂ) fun _ => (rh ι h ((gE k).symm ⟨φ, hφ.1⟩)).val.charpoly.roots).symm⟩, ?_⟩
    rw [roots_charpoly_map_complex, rh_val_eq_cm_gE, eσ]
    simp
  · have hi : (gE k s : G) ∈ Ine P := AddSubgroup.mem_inertia.2 fun x => by
      have := hs (th k x)
      rw [← th_smul, ← map_sub, map_mem_primeTransport_iff] at this
      exact this
    have h1 := hN _ ⟨(gE k s).2, hB P hP o hi⟩
    show Matrix.GeneralLinearGroup.map ι.toRingHom (r (gE k s : G)) = 1
    rw [h1, map_one]
  · obtain ⟨y, rfl⟩ := (th k).surjective x
    have e : Ideal.absNorm (TotallyRealModularity.pl k P hP).asIdeal = normOfPlaceUnder k P := by
      rw [ov, Ideal.absNorm_apply, Submodule.cardQuot_apply]; rfl
    rw [e, ← th_smul, ← map_pow, ← map_sub, map_mem_primeTransport_iff, eσ]
    exact hφ.2 y
end AbelianSurfaceModularity
end
end
