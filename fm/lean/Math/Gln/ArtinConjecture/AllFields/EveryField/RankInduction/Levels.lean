import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.InductionDefs
import Gln.ArtinConjecture.AllFields.EveryField.FieldsWeightsLevelsLemmas
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.StableLevel.OrderLines
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.ProPGroup
import Gln.ArtinConjecture.AllFields.GaloisPoints.LargeLevels
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Divisibility.IdealsAndMinors
namespace ArtinAllFields.EF.RankInduction₂
open ArtinSoluble ArtinSoluble.CA Gal Filter IsLocalRing Ideal.Quotient
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n : ℕ} {S T : D.K.Lev} {v : D.K.Prime}

instance : Nonempty A.Level := ⟨⊥⟩
instance : (far A).NeBot := map_neBot
theorem eventually_far {Φ : D.K.Lev → Prop} :
    (∀ᶠ S in far A, Φ S) ↔ ∃ S, D.IsLevel A.set S ∧ ∀ T, D.IsLevel A.set T → S ≤ T → Φ T := by
  rw [far, eventually_map, eventually_atTop]
  exact ⟨fun ⟨S, h⟩ => ⟨S, S.2, fun T t => h ⟨T, t⟩⟩, fun ⟨S, s, h⟩ => ⟨⟨S, s⟩, fun T => h T T.2⟩⟩
theorem high_le : high A ≤ far A := inf_le_left
theorem deep_of_mem (h : v.place ∈ A.set) : Deep v := A.isDeep h _
theorem far_isLevel : ∀ᶠ S in far A, D.IsLevel A.set S ∧ S.IsDeep := eventually_map.2 (.of_forall fun S : A.Level => ⟨S.2, S.isDeep⟩)
theorem far_ge (h : D.IsLevel A.set S) : ∀ᶠ T in far A, S ≤ T := eventually_far.2 ⟨S, h, fun _ _ => id⟩
theorem exists_subclass (h : D.IsLevel A.set S) (T : D.K.Lev) :
    ∃ A' : D.Cls, A'.set ⊆ A.set ∧ D.IsLevel A'.set S ∧ ∀ w ∈ A'.set, w ∈ T → w ∈ S := by
  refine ⟨⟨{w ∈ A.set | w ∈ S ∨ w.char ∉ Place.char '' T.set}, fun g m w k => ⟨A.stable g m w k.1, k.2.imp (h.1 g m w) (by simp)⟩,
    fun w k => A.moving w k.1, fun w k => A.split w k.1, fun g m M X f => ?_⟩, fun _ => And.left,
    ⟨h.1, fun w m => (h.2 w m).imp_right (⟨·, .inl m⟩)⟩, fun w k t => k.2.resolve_right (· ⟨w, t, rfl⟩)⟩
  obtain ⟨w, a, b, c⟩ := A.dense g m M _ (f.union T.isLevel.finite)
  exact ⟨w, ⟨a, .inr (b ∘ .inr)⟩, b ∘ .inl, c⟩
theorem StableLevel.far_mem (a : v.place ∈ A.set) : ∀ᶠ T in far A, v ∈ T.primes :=
  (far_ge ((⊥ : A.Level).add a).2).mono fun T l => T.mem_primes.2 (l ((⊥ : A.Level).mem_add a))
theorem StableLevel.exists_Γ (S : D.K.Lev) {g : D.K.G} (e : D.K.ε g = 1) : ∃ x : D.K.G, ↑x ∈ EisensteinLadder.pKer S ∧ ↑(g * x) ∈ D.Γ := by
  have pw {U : Subgroup (𝔾 p)} (h : ∀ h ∈ D.K.G, ∀ u ∈ U, h * u * h⁻¹ ∈ U) {n : ℤ} : (U.relIndex D.K.G : ℤ) ∣ n → ↑(g ^ n) ∈ U := by
    have : (U.subgroupOf D.K.G).Normal := ⟨fun x m y => h y y.2 x m⟩
    rintro ⟨n, rfl⟩
    rw [zpow_mul, zpow_natCast]; exact (U.subgroupOf D.K.G).zpow_mem (Subgroup.pow_index_mem _ g) n
  choose a b h using fun k => (((Fact.out : p.Prime).coprime_iff_not_dvd.2 D.coprime_K).pow_left k).isCoprime
  obtain ⟨x, -, c⟩ := isCompact_univ.exists_mapClusterPt (f := atTop) (u := fun k : ℕ => g ^ (-(a k * (p ^ k : ℕ)))) (by simp)
  refine ⟨x, Subgroup.mem_sInf.2 fun U u => ((U.isClosed_of_isOpen u.1.isOpen).preimage continuous_subtype_val).mem_of_mapClusterPt c ?_,
    (D.isClosed_Γ.preimage (continuous_subtype_val.comp (continuous_const_mul g))).mem_of_mapClusterPt c (.of_forall fun k => ?_)⟩
  · obtain ⟨n, e⟩ := u.1.4
    exact (eventually_ge_atTop n).mono fun k l => by
      obtain ⟨z, k⟩ := ((Int.natCast_dvd_natCast.2 (pow_dvd_pow p l)).mul_left (a k)).neg_right
      rw [k, zpow_mul, zpow_natCast]; exact U.zpow_mem (e g g.2) z
  · rw [Set.mem_preimage, Function.comp, ← zpow_one_add]
    exact ⟨(pw (fun h m => D.galois_L.conj_mem h (D.K_le_F m)) ⟨b k, by linear_combination -h k⟩).1, D.K.ε.ker.zpow_mem e _⟩
theorem far_frob (S : D.K.Lev) {U : Set D.K.G} (o : IsOpen U) (c : ∀ g ∈ U, ∀ x, x * g * x⁻¹ ∈ U)
    (k : ∀ g ∈ U, ∀ x : D.K.G, ↑x ∈ EisensteinLadder.pKer S → g * x ∈ U) (ne : ∃ g ∈ U, D.K.ε g = 1) :
    ∃ v : D.K.Prime, v.place ∈ A.set ∧ v ∉ S.primes ∧ frob v ∈ U ∧ ∀ᶠ T in far A, v ∈ T.primes := by
  obtain ⟨g, u, e⟩ := ne
  obtain ⟨x, hx, Γ⟩ := StableLevel.exists_Γ S e
  obtain ⟨M, hM⟩ := BaseChange₃.AuxiliaryPrimeTowers.exists_coset ((D.K.K.isOpen.isOpenMap_subtype_val _ o).mem_nhds ⟨_, k g u x hx, rfl⟩)
  obtain ⟨w, a, b, -, φ, fr, m⟩ := A.dense _ Γ M _ S.isLevel.finite
  obtain ⟨φ, u, rfl⟩ : ∃ y ∈ U, y.1 = φ := (hM _ m).imp fun _ h => ⟨h.1, h.2.trans (mul_inv_cancel_left _ _)⟩
  have fr := ((Place.Split.isFrob_iff (inf_le_left.trans ((A.split w a).trans D.Γ_le_K)) le_top).2 (Place.isFrob_top.2 fr)).smul (D.K.mover_mem w)
  have a := A.stable _ (D.K_le_F (D.K.mover_mem w)) w a
  rw [D.K.mover_smul] at fr a
  have n : D.K.prime w ∉ S.primes := fun h => b ⟨w, S.prime_mem_primes.1 h, rfl⟩
  let y : D.K.G := ⟨_, D.K.mover_mem w⟩
  exact ⟨_, a, n, mul_inv_cancel_left (y * φ * y⁻¹) (frob (D.K.prime w)) ▸ k _ (c φ u y) _
    (EisensteinLadder.inertia_le_pKer (mt S.mem_primes.2 n) (fr.isFrob_iff.1 (isFrob_frob _))), StableLevel.far_mem a⟩

namespace StableLevel
open BaseChange₃.LocalLines
variable (A)
theorem exists_frob (S : D.K.Lev) {g} (e : D.K.ε g = 1) : ∃ v : D.K.Prime, v.place ∈ A.set ∧ v ∉ S.primes ∧ ∀ a : S.homs (ZMod p), a.1 (frob v) = a.1 g :=
  (far_frob (A := A) S (U := {x | ∀ a : S.homs (ZMod p), a.1 x = a.1 g})
    (by rw [Set.setOf_forall]; exact isOpen_iInter_of_finite fun a => (isOpen_discrete {a.1 g}).preimage (S.mem_homs_zmod.1 a.2).2.1)
    (fun _ h _ a => (hom_conj a.2 _ _).trans (h a)) (fun _ h x m a => by
      obtain ⟨f, e⟩ := S.mem_homs_iff.1 a.2
      rw [← h a, e, e, map_mul S.toCl, EisensteinLadder.toCl_pKer m, mul_one]) ⟨g, fun _ => rfl, e⟩).imp fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩

theorem admitsPrimeExtension_set : AdmitsPrimeExtension D.K A.set := fun S g e => by
  obtain ⟨v, m, n, h⟩ := exists_frob A S e
  rw [S.mem_primes] at n
  refine ⟨S.add v.place, v, S.le_add _, by rw [S.primes_add, D.K.prime_place], S.mem_add_self _, n, fun w t k => ?_⟩
  obtain ⟨u, hu, rfl⟩ := Or.resolve_left t k
  have e := (D.K.prime_smul hu).trans (D.K.prime_place v)
  have m := A.stable u (D.K_le_F hu) _ m
  refine ⟨e, m, A.isDeep m _, fun a ha => ?_⟩
  rw [← van_place ha, e, ← show a _ = a g from h ⟨a, ha⟩]
  exact ⟨(· _ (frob_mem v)), fun z => (rs_eq_zero_iff_van (a := ⟨a, ha⟩)).1 (eq_zero_of_frob _
    (fun x => (S.mem_homs_zmod.1 ha).2.2 _ n (Tate.toK x)) (φ := ⟨frob v, frob_mem v, (frob v).2⟩) (isFrob_frob v) z)⟩

theorem exists_local : ∀ μ : Mark D.K, μ.Ok D → ∃ (l : Dec μ.prime →ₜ* Multiplicative ℤ_[p]) (g : Dec μ.prime), ↑g = μ.el ∧ (l g).toAdd ≠ 0 ∧
    (Wild μ.prime ∨ ∀ g : Dec μ.prime, g.1.1 ∈ μ.prime.place.I → l g = 1) := by
  let ι (v : D.K.Prime) : Dec v →ₜ* (v.place.D ⊓ D.K.G : Subgroup _) := ⟨.mk' (fun g => ⟨g.1, g.2, g.1.2⟩) fun _ _ => rfl,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  rintro (⟨v, a, b⟩ | ⟨v, g⟩) ok
  · obtain ⟨u, h, k⟩ := v.1.place.exists_unramChar D.K.K
    obtain ⟨l, h, k⟩ : ∃ l : Dec v.1 →ₜ* Multiplicative ℤ_[p], (∀ g : Dec v.1, g.1.1 ∈ v.1.place.I → l g = 1) ∧ l ⟨_, frob_mem _⟩ = .ofAdd 1 :=
      ⟨u.comp (ι v), fun g => h (ι v g), k _ (isFrob_frob _)⟩
    have : (l (⟨_, frob_mem _⟩ ^ (a + 1) * ⟨_, tau_mem v.2⟩ ^ b)).toAdd ≠ 0 := by
      rw [map_mul, map_pow, map_pow, h ⟨_, tau_mem v.2⟩ (isTau_tau v.2).1.1.1, k]; simp [Nat.cast_add_one_ne_zero]
    exact ⟨l, _, by rfl, this, .inr h⟩
  · obtain ⟨a, h⟩ := ArtinSoluble.R.Divides.exists_form (p := p) (G := v.1.H) fun h => ok.2 ⟨g.2, h⟩
    exact ⟨a.comp ((toCl _ _).comp (ι v)), g, rfl, fun e => h ((congrArg a (cl_coe (g := ι v g))).trans e), .inl v.2⟩

theorem padicInt_ringHom_injective₃ {B : Type} [CommRing B] [IsDomain B] [CharZero B] (f : ℤ_[p] →+* B) : Function.Injective f :=
  (injective_iff_map_eq_zero f).2 fun x h => by_contra fun ne => by
    rw [PadicInt.unitCoeff_spec ne, map_mul, map_pow, map_natCast] at h
    exact mul_ne_zero ((Units.isUnit _).map f).ne_zero (pow_ne_zero _ (NeZero.ne _)) h
end StableLevel

theorem far_hom (X : Finset D.K.Prime) (l : ∀ v : X, Dec v.1 →ₜ* Multiplicative ℤ_[p])
    (h : ∀ v : X, Wild v.1 ∨ v.1.place ∈ A.set ∨ ∀ g : Dec v.1, g.1.1 ∈ v.1.place.I → l v g = 1) :
    ∃ ψ : D.K.G → ℤ_[p], (∀ (v : X) (g : Dec v.1), ψ g = (l v g).toAdd) ∧ ∀ᶠ S in far A, ψ ∈ S.homs ℤ_[p] := by
  classical
  obtain ⟨S, -, m, -⟩ := BaseChange₃.AuxiliaryPrimeTowers.exists_addAll (wildLev D.K) fun v : X => v.1.place
  obtain ⟨T, le, q, H⟩ := StableLevel.prescribe S (StableLevel.admitsPrimeExtension_set A) (fun _ => True) fun _ _ g a b => ⟨g, a, b, trivial⟩
  obtain ⟨ψ, hψ, e⟩ := H fun v => if k : v ∈ X then ⟨fun g => (l ⟨v, k⟩ ⟨Tate.toK g, g.2.1⟩).toAdd,
    fun g h => map_mul (l ⟨v, k⟩) ⟨Tate.toK g, g.2.1⟩ ⟨Tate.toK h, h.2.1⟩, (l ⟨v, k⟩).continuous.comp ((continuous_subtype_val.subtype_mk _).subtype_mk _)⟩ else 0
  have eq (v : X) (g : Dec v.1) : ψ g = (l v g).toAdd := by
    have := e v (S.mem_primes.2 (m v)) ⟨g.1, g.2, g.1.2⟩
    rwa [dif_pos v.2] at this
  refine ⟨ψ, eq, ?_⟩
  have k := T.mem_homs_padic.1 hψ
  filter_upwards [T.primes.eventually_all.2 fun v _ => eventually_all.2 (StableLevel.far_mem (A := A) (v := v))] with V hV
  refine V.mem_homs_padic.2 ⟨k.1, k.2.1, StableLevel.unr_place hψ fun v n g i => (em (v.place ∈ T)).elim (fun t => ?_) (k.2.2 _ · g i)⟩
  have a : v.place ∉ A.set := fun a => n (V.mem_primes.1 (hV v (T.mem_primes.2 t) a))
  by_cases x : v ∈ X
  · exact (eq ⟨v, x⟩ ⟨g, v.place.I_le_D i⟩).trans (((h ⟨v, x⟩).resolve_left fun w => n (V.isLevel.2 w)).resolve_left a _ i)
  · have := e v (S.mem_primes.2 (by_contra fun n => a (q _ t n).1)) ⟨g, v.place.I_le_D i, g.2⟩
    rwa [dif_neg x] at this
theorem far_marks {ι : Type} [Finite ι] (μ : ι → Mark D.K) (ok : ∀ i, (μ i).Ok D) (h : Function.Injective fun i => (μ i).prime) (c : ι → ℤ) :
    ∃ (ψ : D.K.G → O) (u : O), u ≠ 0 ∧ (∀ i, ψ (μ i).el = u * c i) ∧ (∀ v ∈ DistinguishedWildPrimes D, ∀ g ∈ Dec v.1, ψ g = 0) ∧ ∀ᶠ S in far A, ψ ∈ S.homs O := by
  classical
  let _ := Fintype.ofFinite ι
  choose l g e ne unr using fun i => StableLevel.exists_local _ (ok i)
  choose r hr using fun i => Finset.dvd_prod_of_mem (fun i => (l i (g i)).toAdd) (Finset.mem_univ i)
  have (v : D.K.Prime) : ∃ f : Dec v →ₜ* Multiplicative ℤ_[p], (Wild v ∨ ∀ g : Dec v, g.1.1 ∈ v.place.I → f g = 1) ∧ ((∀ i, (μ i).prime ≠ v) → f = 1) ∧
      ∀ i, (μ i).prime = v → ∀ x : Dec v, ↑x = (μ i).el → (f x).toAdd = (l i (g i)).toAdd * (r i * c i) := by
    by_cases! k : ∀ i, (μ i).prime ≠ v
    · exact ⟨1, .inr fun _ _ => rfl, fun _ => rfl, fun i e => (k i e).elim⟩
    obtain ⟨i, rfl⟩ := k
    let m : Multiplicative ℤ_[p] →ₜ* Multiplicative ℤ_[p] := ⟨(AddMonoidHom.mulRight (r i * c i)).toMultiplicative, continuous_mul_const (M := ℤ_[p]) _⟩
    refine ⟨m.comp (l i), (unr i).imp_right fun h g k => (congrArg m (h g k)).trans (map_one m), fun k => (k i rfl).elim, fun j k x hx => ?_⟩
    obtain rfl := h k
    obtain rfl := Subtype.ext (hx.trans (e j).symm)
    rfl
  choose f a b d using this
  obtain ⟨ψ, eq, ev⟩ := far_hom (A := A) ((wildLev D.K).primes ∪ Finset.univ.image fun i => (μ i).prime) (f ·) fun v => (a v).imp_right .inr
  refine ⟨fun g => padicIntHom p O (ψ g), padicIntHom p O (∏ i, (l i (g i)).toAdd), (map_ne_zero_iff _ (StableLevel.padicInt_ringHom_injective₃ _)).2 (Finset.prod_ne_zero_iff.2 fun i _ => ne i),
    fun i => ?_, fun v m g k => ?_, ev.mono fun S h => ⟨by simp [h.1], fun g m => by simp [h.2 g m]⟩⟩
  · dsimp only
    rw [← e, (eq ⟨(μ i).prime, by simp⟩ (g i)).trans (d _ i rfl _ (e i)), ← mul_assoc, ← hr, map_mul, map_intCast]
  refine (congrArg _ ((eq ⟨v, Finset.mem_union_left _ (Wild.mem v.2 _)⟩ ⟨g, k⟩).trans (DFunLike.congr_fun (b v fun i e => ?_) _))).trans (map_zero (padicIntHom p O))
  have := ok i
  generalize μ i = ν at e this
  cases ν with
  | tame w => exact w.2 ((show w.1 = v.1 from e) ▸ v.2)
  | wild w => exact this.1 ((show w = v from Subtype.ext e) ▸ m)
theorem homs_span {B : Type} [CommRing B] [IsDomain B] [CharZero B] [IsCNL B] [Algebra O B] [IsLocalHom (algebraMap O B)] {ψ} (h : ψ ∈ S.homs B) :
    ψ ∈ Submodule.span B ((algebraMap O B ∘ ·) '' {ξ ∈ S.homs O | ∀ g, ψ g = 0 → ξ g = 0}) := by
  let _ := ((algebraMap O B).comp (padicIntHom p O)).toAlgebra
  have : FaithfulSMul ℤ_[p] B := (faithfulSMul_iff_algebraMap_injective _ _).2 (StableLevel.padicInt_ringHom_injective₃ _)
  have hp : (p : B) ∈ maximalIdeal B := by simpa using map_nonunit (algebraMap O B) _ IsScal.p_mem
  obtain ⟨f, hf⟩ := S.mem_homs_iff.1 h
  obtain ⟨n, e, -⟩ := IsFiniteZpModule.exists_equiv (p := p) S.LevelClassGroup
  let a : (Fin n → ℤ_[p]) →+ B := .mk' (fun x => (f (e.symm (1, .ofAdd x))).toAdd) fun x y => by
    rw [← toAdd_mul, ← map_mul, ← map_mul, Prod.mk_mul_mk, one_mul]; rfl
  let L : (Fin n → ℤ_[p]) →ₗ[ℤ_[p]] B := ⟨a.toAddHom, fun c x => sub_eq_zero.1 <|
    ((maximalIdeal B).iInf_pow_eq_bot_of_isLocalRing Ideal.IsPrime.ne_top').le <| Ideal.mem_iInf.2 fun k => by
      obtain ⟨d, e⟩ := Ideal.mem_span_singleton.1 (c.appr_spec k)
      change a (c • x) - c • a x ∈ _
      rw [eq_add_of_sub_eq e]
      simp only [← Nat.cast_pow, add_smul, mul_smul, Nat.cast_smul_eq_nsmul, map_add, map_nsmul, add_sub_add_right_eq_sub, ← smul_sub]
      rw [nsmul_eq_mul, Nat.cast_pow]; exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hp k)⟩
  have mem (g) : ψ g ∈ LinearMap.range L := by
    obtain ⟨⟨t, x⟩, k⟩ := e.symm.surjective (S.toCl g)
    have : f (e.symm (t, 1)) = 1 := ((f.comp (e.symm.toMonoidHom.comp (.inl _ _))).isOfFinOrder (Submonoid.isOfFinOrder_coe.1 t.2)).eq_one'
    exact ⟨x.toAdd, by rw [hf, ← k, ← Prod.fst_mul_snd (t, x), map_mul, map_mul, this, one_mul]; rfl⟩
  obtain ⟨r, b⟩ := Module.basisOfFiniteTypeTorsionFree' (R := ℤ_[p]) (M := LinearMap.range L)
  let ξ (i g) := padicIntHom p O (b.coord i ⟨_, mem g⟩)
  have z (i g) (e : ψ g = 0) : ξ i g = 0 := by simp only [ξ, show (⟨_, mem g⟩ : LinearMap.range L) = 0 from Subtype.ext e, map_zero]
  refine Set.mem_of_eq_of_mem (y := ∑ i, (b i).1 • (algebraMap O B ∘ ξ i)) (funext fun g => ?_) (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨ξ i, ⟨⟨fun _ _ => by simp only [ξ, ← map_add, h.1]; rfl, fun g m => z i g (h.2 g m)⟩, z i⟩, rfl⟩))
  refine (congrArg Subtype.val (b.sum_repr ⟨_, mem g⟩)).symm.trans ?_
  rw [Submodule.coe_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => mul_comm (algebraMap O B (ξ i g)) _
theorem far_L1 : ∀ᶠ S in far A, S.L1 := by
  have (η : (wildLev D.K).homs (ZMod p)) : ∀ᶠ S in far A, (∀ w ∈ S, w.IsDeep D.K.G → BaseChange₃.Van η.1 w) → ∀ g, D.K.ε g = 1 → η.1 g = 0 := by
    by_cases! h : ∀ g, D.K.ε g = 1 → η.1 g = 0
    · exact .of_forall fun _ _ => h
    obtain ⟨g, e, ne⟩ := h
    obtain ⟨v, a, -, h⟩ := StableLevel.exists_frob A (wildLev _) e
    exact (StableLevel.far_mem a).mono fun S m k => (ne (h η ▸ k _ (S.mem_primes.1 m) (A.isDeep a _) _ (frob_mem v))).elim
  filter_upwards [eventually_all.2 this, far_isLevel] with S h l η m k
  exact BaseChange₃.LocalLines.eq_smul_σ m (h ⟨η, BaseChange₃.AuxiliaryPrimeTowers.mem_homs_of_van m fun w s n => k w s ((l.2 w s).resolve_left n)⟩ k)
instance high_neBot : (high A).NeBot := by
  classical
  refine frequently_iff_neBot.1 fun no => ?_
  obtain ⟨v, a, -⟩ := StableLevel.exists_frob A (wildLev _) (map_one _)
  obtain ⟨S, s, hS⟩ := eventually_far.1 (no.and (far_L1.and (StableLevel.far_mem a)))
  have m := (hS S s le_rfl).2.2
  have sp {w} (a : w ∈ A.set) : w.D ≤ D.K.G := (A.split w a).trans D.Γ_le_K
  obtain ⟨T₀, le, q, H⟩ := StableLevel.prescribe S (StableLevel.admitsPrimeExtension_set A) (fun _ => True) fun _ _ g a b => ⟨g, a, b, trivial⟩
  obtain ⟨T, le', t, -⟩ := (StableLevel.IsSupportedOnAllowedPlaces.add s.2 fun w a b => (q w a b).1).sat D.K_le_F A.stable
  obtain ⟨u, φ, -, u1, -⟩ := BaseChange₃.LocalLines.exists_unram D.K v.place
  obtain ⟨ψ, hψ, e⟩ := H (Pi.single v u)
  have van (w) (m : w ∈ S) (ne : ∀ g ∈ D.K.G, g • w ≠ v.place) : BaseChange₃.Van ψ w := (BaseChange₃.LocalLines.van_place hψ w).1 fun g k => by
    have := e _ (S.prime_mem_primes.2 m) ⟨g, k, g.2⟩
    rwa [Pi.single_eq_of_ne fun e => ne _ (D.K.mover_mem w) (by rw [D.K.mover_smul, e])] at this
  obtain ⟨η, hη, wild, eq, inv⟩ := StableLevel.exists_cores D.K_le_F t.1 (T₀.homs_mono le' hψ)
    (fun w k => van w (S.isLevel.2 k) fun g _ e => (A.moving _ a).not_mem_pPlaces (e ▸ Place.smul_mem_pPlaces.2 k)) (fun x k => sp (A.stable x k _ a))
    fun x k n => van _ (s.1 x k _ (S.mem_primes.1 m)) fun g k e => n ((mul_mem_cancel_left k).1 (sp a ((mul_smul g x _).trans e)))
  have wit {Z : Set (Place p)} (ne : Z.Nonempty) (l : Z ⊆ pPlaces p) : ∃ w ∈ Z, ∃ g : D.K.G, ↑g ∈ w.D ∧ D.K.σ g ≠ 0 ∧ BaseChange₃.bar η g = 0 :=
    ne.imp fun w m => ⟨m, (D.f1 w (l m)).imp fun g h => ⟨h.1, h.2, by simp [BaseChange₃.bar, wild w (l m) g h.1]⟩⟩
  have w₁ := wit D.E.P_nonempty D.E.P_subset
  have w₂ := wit D.E.nonempty_Pbar D.E.Pbar_subset_pPlaces
  obtain ⟨V, l, k, _, _, -, L⟩ := StableLevel.exists_lines D.K_le_F (StableLevel.admitsPrimeExtension_set A) A.stable t.2 (fun x k w a h g i =>
    have j := Place.conj_mem_D_smul.2 i
    (congrArg PadicInt.toZMod (inv x k g ⟨_, sp (A.stable x k w a) j⟩ rfl)).symm.trans (h _ j)) hη (fun z => by
      have := congrFun z (Tate.toK φ)
      rw [BaseChange₃.bar, eq _ φ.2.1, e v m, Pi.single_eq_same, u1, map_one] at this
      exact one_ne_zero this) w₁ w₂
  have := hS V ⟨k.1, k.2⟩ (le.trans (le'.trans l))
  exact this.1 ⟨⟨w₁.imp fun w h => ⟨h.1, D.f1 w (D.E.P_subset h.1)⟩, w₂.imp fun w h => ⟨h.1, D.f1 w h.1.1⟩, this.2.1⟩, L.l2⟩

end ArtinAllFields.EF.RankInduction₂
