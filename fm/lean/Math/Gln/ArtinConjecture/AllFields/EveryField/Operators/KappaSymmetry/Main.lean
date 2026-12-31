import Gln.ArtinConjecture.AllFields.EveryField.Operators.KappaSymmetry.DecreasingWeights
import Gln.ArtinConjecture.AllFields.EveryField.Operators.KappaSymmetry.FourierInversion
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
open Filter Topology Function IsLocalRing
namespace ArtinAllFields.EF.Op.KappaSymmetry
open ArtinSoluble (PComplete IsFiniteZpModule)
open ArtinSoluble.L ArtinSoluble.L.Loc ArtinSoluble.L.Vec
open ArtinSoluble.C.Rec (Pole)
open _root_.ArtinAllFields.EF.An (ref tn)
open _root_.ArtinAllFieldsProofs.DistributionProduct _root_.ArtinAllFieldsProofs.DistributionProduct.ReferenceLeadingMinors

theorem symm_of {C A Q B : Type} [CommMonoid C] [CommGroup A] [CommGroup Q] [CommGroup B] {j : A →* Q} (inj : Injective j) (π : A →* B)
    (c : ℕ+ → ℕ → C → ℕ+ → ℕ → C → A) (k : ℕ+ → C → ℕ+ → C → B) (sc : ℕ+ → ℕ → C → Q) (sc₂ : ℕ → ℕ → C → Q) (red : ∀ a i x b i' y, π (c a i x b i' y) = k a x b y)
    (hA : ∀ a i x b y, j (c a i x b (i + a) y) = sc a i x * sc b (i + a) y / sc (a + b) i (x * y))
    (hB : ∀ i i' x y, i < i' → j (c 1 i x 1 i' y) = sc 1 i x * sc 1 i' y / sc₂ i i' (x * y)) (a x b y) : k a x b y = k b y a x := by
  have coc (a x b y d z) : k a x b y * k (a + b) (x * y) d z = k b y d z * k a x (b + d) (y * z) := by
    have : c a 0 x b (0 + a) y * c (a + b) 0 (x * y) d (0 + (a + b : ℕ+)) z = c b (0 + a) y d (0 + a + b) z * c a 0 x (b + d) (0 + a) (y * z) := inj <| by
      simp only [map_mul, hA]
      simp only [PNat.add_coe, add_assoc, mul_assoc x]
      apply Additive.ofMul.injective; simp only [ofMul_mul, ofMul_div]; abel
    simpa only [map_mul, red] using congrArg π this
  have step {b y} (h : ∀ x, k 1 x b y = k b y 1 x) (a x) : k a x b y = k b y a x := by
    induction a with
    | one => exact h x
    | succ a ih => exact mul_one x ▸ mul_left_cancel (a := k a x 1 1) (by rw [coc, h, mul_comm 1 y, add_comm 1 b, ← coc, ih, mul_comm x y, add_comm a b, coc])
  refine step (fun x => (step (fun y => ?_) b y).symm) a x
  have : c 1 0 y 1 1 x * (c 1 1 y 1 2 x * c 1 0 x 1 2 y) = c 1 0 x 1 1 y * (c 1 0 y 1 2 x * c 1 1 x 1 2 y) := inj <| by
    simp (disch := omega) only [map_mul, hB, mul_comm y x]
    apply Additive.ofMul.injective; simp only [ofMul_mul, ofMul_div]; abel
  simpa only [map_mul, red, mul_left_inj] using congrArg π this

variable {p : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] (F : Model 𝔈 K) (s : Bool) {N a b : ℕ}
  [NeZero N] [NeZero a] [NeZero b] {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} (S : Site K E) {Λ : Type} [CommRing Λ] [IsLocalRing Λ]
  [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ] [PComplete p Λ] [Algebra (Z2 p) Λ]

variable (K Λ) in
theorem exists_step (e : ℕ) : ∃ m : ℕ, 0 < m ∧ ∀ N (w : Fin N → ℤ) (g : GL (Fin N) K),
    Ideal.Quotient.mk (maximalIdeal Λ ^ e) (ref Λ (fun i => w i * m) g) = Ideal.Quotient.mk _ (ref Λ 0 g) := by
  refine ⟨(p ^ e).totient, Nat.totient_pos.2 (NeZero.pos _), fun N w g => ?_⟩
  by_cases h : g ∈ An.iwahoriSubgroup₈ K N
  swap; · simp only [ReferenceFunctionExponents.referenceFunction_of_notMem Λ _ h]
  simp only [ReferenceFunctionExponents.referenceFunction_of_mem Λ _ h]
  rw [Ideal.Quotient.eq, ← map_sub]
  refine Ideal.mem_of_dvd _ (map_dvd _ (a := (p : ℤ_[p]) ^ e) ?_) (by simpa using Ideal.pow_mem_pow (PComplete.mem_maximalIdeal p Λ) e)
  rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.sub_mem_ker_iff]
  simp only [ReferenceFunctionExponents.val, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  have n := ReferenceFunctionExponents.minor_ne (inv_mem h) i
  obtain ⟨t, k⟩ : ∃ t : ℤ, ReferenceFunctionExponents.expo (fun i => w i * (p ^ e).totient) i = t * (p ^ e).totient + ReferenceFunctionExponents.expo 0 i :=
    ⟨ReferenceFunctionExponents.expo w i - ReferenceFunctionExponents.expo 0 i, by simp only [ReferenceFunctionExponents.expo, Pi.zero_apply]; split_ifs <;> ring⟩
  obtain ⟨u, hu⟩ := ((zpow_ne_zero t n).isUnit.map ReferenceFunctionExponents.cycHom).map (PadicInt.toZModPow e)
  have := congrArg Units.val (ZMod.pow_totient u)
  rw [Units.val_pow_eq_pow_val, hu, ← map_pow, ← map_pow] at this
  rw [k, ReferenceFunctionExponents.cyc_add n, map_mul, zpow_mul, zpow_natCast]
  exact (congrArg (· * _) this).trans (one_mul _)

theorem dist_swap {X B : Type} [TopologicalSpace X] [CommRing B] {m : Set (X × X) → B} (d : Kron.IsDist .univ m) : Kron.IsDist .univ fun U => m (Prod.swap ⁻¹' U) :=
  have k {V : Set (X × X)} (t : Kron.IsTest .univ V) : Kron.IsTest .univ (Prod.swap ⁻¹' V) :=
    ⟨(Homeomorph.prodComm _ _).isCompact_preimage.2 t.compact, t.isOpen.preimage continuous_swap, Set.subset_univ _⟩
  fun _ _ t t' h => d _ _ (k t) (k t') (h.preimage _)

theorem adic_swap {X B : Type} [CommRing B] (I : Ideal B) (m : Set (X × X) → B) (f) : adic I (fun U => m (Prod.swap ⁻¹' U)) f = adic I m fun z => f z.swap := rfl

theorem clopen_swap {X : Type} [TopologicalSpace X] {U : Set (X × X)} (h : IsClopen (Prod.swap ⁻¹' U)) : IsClopen U := (h.preimage continuous_swap :)

theorem exists_pair {Z A : Type} [CommGroup Z] [TopologicalSpace Z] [IsTopologicalGroup Z] [CompactSpace Z] [T2Space Z] [CommGroup A] {H : OpenSubgroup (Z × Z)}
    (χ : _ ⧸ H.toSubgroup →* A) : ∃ ϰ ϰ' : Z →* A, IsLocallyConstant ϰ ∧ IsLocallyConstant ϰ' ∧ ∀ z : Z × Z, χ z = ϰ z.1 * ϰ' z.2 :=
  have l := (LocalMeasure.smooth_mk H).comp χ
  ⟨(χ.comp (QuotientGroup.mk' _)).comp (.inl _ _), (χ.comp (QuotientGroup.mk' _)).comp (.inr _ _), l.comp_continuous (.prodMk_left 1), l.comp_continuous (.prodMk_right 1),
    fun z => DFunLike.congr_fun (χ.comp (QuotientGroup.mk' _)).coprod_unique.symm z⟩

theorem centralCharacter_apply (w : Fin N → ℤ) (ϰ : (Z2 p)ˣ →* Λˣ) (z) : cch F w ϰ z = ϰ z * ref Λ w (cen N F z) := rfl

variable (a b E Λ) in
def rho : (Z2 p)ˣ × (Z2 p)ˣ →* E.𝔸 Λ := both E (cch (N := a) F 0 1) (cch (N := b) F 0 1)

theorem cont_rho : IsCont (E.𝕀 Λ) (rho F a b E Λ) := cont_both (ϰ := 1) (ϰ' := 1) F 0 0 (.const 1) (.const 1)

theorem rho_apply (z) : rho F a b E Λ z = algebraMap Λ _ (ref Λ 0 (cen a F z.1) * ref Λ 0 (cen b F z.2)) := by
  simp only [rho, both_apply, centralCharacter_apply, MonoidHom.one_apply, Units.val_one, one_mul]

variable [Algebra (Witt p) Λ] [Agree p Λ] {k : Type} [Field k] [NumberField k] (Q : ArtinSoluble.L.Op.Quad p k 𝔈) (root : ∃ ζ : K, IsPrimitiveRoot ζ p)
include Q root

theorem kap_swap (hS : S.IsUniv) {ι : Λ →+* ℂ_[p]} (hι : IsPoint ι) (inj : Injective ι) (hw : ∀ z : Witt p, ι (algebraMap _ Λ z) = z) {ϰ ϰ' : (Z2 p)ˣ →* Λˣ}
    (h : IsLocallyConstant ϰ) (h' : IsLocallyConstant ϰ') : kap F s S (a := a) (b := b) 0 0 ϰ ϰ' = kap F s S (a := b) (b := a) 0 0 ϰ' ϰ := by
  have := inj.isDomain ι
  obtain ⟨A, _, j, sc, ij, cob⟩ := exists_cob F s S hι hw Q root inj hS
  obtain ⟨C, mem⟩ : ∃ C : Submonoid ((Z2 p)ˣ →* Λˣ), ∀ {ϰ}, ϰ ∈ C ↔ IsLocallyConstant ϰ :=
    ⟨⟨⟨{ϰ | IsLocallyConstant ϰ}, fun h k => IsLocallyConstant.mul h k⟩, IsLocallyConstant.const 1⟩, .rfl⟩
  have (a b : ℕ+) (w : Fin a → ℤ) (w' : Fin b → ℤ) (x y : C) : IsUnit (kap F s S w w' x.1 y.1) :=
    (isKappa F s a b S Λ Q root).toIsUnitDist.isUnit_adic (cont_both F w w' (mem.1 x.2) (mem.1 y.2))
  choose u hu using this
  refine LocalMeasure.eq_of_mk (E.𝕀 Λ) fun e => ?_
  obtain ⟨m, pos, st⟩ := exists_step K Λ e
  let W (N i : ℕ) (t : Fin N) : ℤ := -(i + t) * m
  have app (a b i) : Fin.append (W a i) (W b (i + a)) = W (a + b) i := funext (Fin.addCases (by simp [W]) (by simp [W, add_assoc]))
  have lt {x y : ℤ} (h : x < y) : -y * m < -x * m := mul_lt_mul_of_pos_right (neg_lt_neg h) (by omega)
  let π := Units.map (Ideal.Quotient.mk (E.𝕀 Λ ^ e)).toMonoidHom
  have hπ {u v} : π u = π v ↔ Ideal.Quotient.mk (E.𝕀 Λ ^ e) u.val = Ideal.Quotient.mk _ v.val := Units.ext_iff
  have := symm_of ij π (fun a i x b i' y => u a b (W a i) (W b i') x y) (fun a x b y => π (u a b 0 0 x y)) (fun a i x => sc a (W a i) x)
    (fun i i' x => sc _ (Fin.append (W 1 i) (W 1 i')) x) ?_ ?_ ?_ ⟨a, NeZero.pos a⟩ ⟨ϰ, mem.2 h⟩ ⟨b, NeZero.pos b⟩ ⟨ϰ', mem.2 h'⟩
  · exact (congrArg _ (hu ⟨a, NeZero.pos a⟩ ⟨b, NeZero.pos b⟩ 0 0 ⟨ϰ, mem.2 h⟩ ⟨ϰ', mem.2 h'⟩)).symm.trans ((hπ.1 this).trans (congrArg _ (hu ..)))
  · intro a i x b i' y
    have d := (isKappa F s a b S Λ Q root).dist
    simp only [hπ, hu, kap, mk_adic d (cont_both F _ _ (mem.1 x.2) (mem.1 y.2))]
    refine congrArg _ (funext fun z => Ideal.Quotient.eq.2 ?_)
    rw [both_apply, both_apply, ← map_sub]
    refine (Ideal.pow_right_mono (Weak.max_le Λ E) e).trans (Ideal.le_comap_pow _ e) (Ideal.Quotient.eq.1 ?_)
    simp only [cch, MonoidHom.coe_mk, OneHom.coe_mk, map_mul, W, st]
  · intro a i x b y
    rw [cob _ _ _ _ _ _ _ (hu ..) (app .. ▸ fun t t' h => lt (by simpa using h)) (mem.1 x.2) (mem.1 y.2), app]; rfl
  · refine fun i i' x y h => cob 1 1 _ _ _ _ _ (hu 1 1 ..) (Fin.strictAnti_iff_succ_lt.2 fun t => ?_) (mem.1 x.2) (mem.1 y.2)
    rw [Subsingleton.elim t 0]
    exact show W 1 i' 0 < W 1 i 0 from lt (by simpa using h)

section
variable {Z : Type} [CommGroup Z] [Finite Z] {π : (Z2 p)ˣ × (Z2 p)ˣ → Z} (l : IsLocallyConstant π) (q : Z)

variable (a b Λ π) in
def Symm : Prop := (adic (E.𝕀 Λ) (fun U => kappa F s b a S Λ (Prod.swap ⁻¹' U)) fun z => Set.indicator {q} 1 (π z) * rho F a b E Λ z) =
  adic (E.𝕀 Λ) (kappa F s a b S Λ) fun z => Set.indicator {q} 1 (π z) * rho F a b E Λ z

include l

theorem symm_of_roots [HasEnoughRootsOfUnity Λ (Monoid.exponent Z)] (hS : S.IsUniv) {ι : Λ →+* ℂ_[p]} (hι : IsPoint ι) (inj : Injective ι)
    (hw : ∀ z : Witt p, ι (algebraMap _ Λ z) = z)
    (pair : ∀ χ : Z →* Λˣ, ∃ ϰ ϰ' : (Z2 p)ˣ →* Λˣ, IsLocallyConstant ϰ ∧ IsLocallyConstant ϰ' ∧ ∀ z, χ (π z) = ϰ z.1 * ϰ' z.2) : Symm F s a b S Λ π q := by
  have := inj.isDomain ι
  have := ι.charZero
  have := Fintype.ofFinite Z
  rw [Symm, ← sub_eq_zero]
  revert q
  refine eq_zero_of_chars (O := Λ) _ fun χ => ?_
  simp only [Algebra.smul_def, mul_sub, Finset.sum_sub_distrib]
  rw [← adic_fibres (dist_swap (isKappa F s b a S Λ Q root).dist) (cont_rho F) l, ← adic_fibres (isKappa F s a b S Λ Q root).dist (cont_rho F) l, sub_eq_zero, adic_swap]
  obtain ⟨ϰ, ϰ', h, h', e⟩ := pair χ
  refine (congrArg _ (funext fun z => ?_)).trans ((kap_swap (a := b) (b := a) F s S Q root hS hι inj hw h' h).trans (congrArg _ (funext fun z => ?_))) <;>
    rw [rho_apply, both_apply, ← RingHom.map_mul, e, centralCharacter_apply, centralCharacter_apply, Units.val_mul] <;> refine congrArg _ ?_
  · rw [Prod.fst_swap, Prod.snd_swap]; ring
  · ring

theorem symm_descend {Λ' : Type} [CommRing Λ'] [IsLocalRing Λ'] [IsNoetherianRing Λ'] [IsAdicComplete (maximalIdeal Λ') Λ'] [PComplete p Λ'] [Algebra (Z2 p) Λ']
    [Algebra (Witt p) Λ'] [Agree p Λ'] (j : Λ →+* Λ') [IsLocalHom j] (inj : Injective j) (hj : ∀ z : Witt p, j (algebraMap _ Λ z) = algebraMap _ Λ' z)
    (h : Symm F s a b S Λ' π q) : Symm F s a b S Λ π q := by
  have I : Injective (E.spec j) := by rw [RingHom.injective_iff_ker_eq_bot, Edge.ker_spec, (RingHom.injective_iff_ker_eq_bot _).1 inj, Ideal.map_bot]
  have le : E.𝕀 Λ ≤ (E.𝕀 Λ').comap (E.spec j) := Ideal.map_le_iff_le_comap.2 fun x h => by
    rw [Ideal.mem_comap, Ideal.mem_comap, Edge.map_algebraMap]
    exact Ideal.mem_map_of_mem _ (E.isHom_id.I_le _ h)
  have r {N} [NeZero N] (g : GL (Fin N) K) : j (ref Λ 0 g) = ref Λ' 0 g := by rw [ref_eq_algebraMap_ref, ← WittRing.alg_alg, hj, WittRing.alg_alg, ← ref_eq_algebraMap_ref]
  have mb (z) : E.spec j (rho F a b E Λ z) = rho F a b E Λ' z := by rw [rho_apply, An.ClassicalWeights.map_alg, rho_apply, j.map_mul, r, r]
  have c : IsCont (E.𝕀 Λ) fun z => Set.indicator {q} 1 (π z) * rho F a b E Λ z := (cont_rho F).mul_left fun _ => (l.comp (Set.indicator {q} 1)).comp _
  have ind (r) : E.spec j (Set.indicator {q} 1 r) = Set.indicator {q} 1 r := by
    simp only [Set.indicator_apply, apply_ite (E.spec j), Pi.one_apply, map_one, map_zero]
  apply I
  rw [map_adic (dist_swap (isKappa F s b a S Λ Q root).dist) c _ le, map_adic (isKappa F s a b S Λ Q root).dist c _ le]
  simp only [RingHom.map_mul, mb, ind, kappa_map F s _ _ S Λ Q root S E.isHom_id j (fun _ _ => rfl) hj]
  exact h
end

theorem swap_univ (hS : S.IsUniv) (U) : kappa F s b a S (Witt p) (Prod.swap ⁻¹' U) = kappa F s a b S (Witt p) U := by
  have κ := isKappa F s a b S (Witt p) Q root
  have κ' := isKappa F s b a S (Witt p) Q root
  by_cases o : IsClopen U
  swap; · exact (κ'.junk _ (mt clopen_swap o)).trans (κ.junk U o).symm
  refine ext_of_cosets (dist_swap κ'.dist) κ.dist (cont_rho (a := a) (b := b) F) (fun H q => ?_) o
  obtain ⟨O, _, _, _, _, _, _, _, ι, _, hι, inj, hw, _⟩ := exists_ring p (Monoid.exponent (_ ⧸ H.toSubgroup))
  exact symm_descend (a := a) (b := b) F s S Q root (LocalMeasure.smooth_mk H) q (algebraMap (Witt p) O) (fun a b e => Subtype.ext (by rw [← hw, e, hw])) (fun _ => rfl)
    (symm_of_roots F s S Q root (LocalMeasure.smooth_mk H) q hS hι inj hw exists_pair)

theorem kappa_symm (U) : kappa F s b a S Λ (Prod.swap ⁻¹' U) = kappa F s a b S Λ U := by
  obtain ⟨G₀, _, _, _, E₀, S₀, hS⟩ := exists_isUniv K
  obtain ⟨π, hπ, e⟩ := hS.exists_hom S
  simp only [← kappa_map F s _ _ S₀ (Witt p) Q root S hπ (algebraMap (Witt p) Λ) e fun _ => rfl, swap_univ F s S₀ Q root hS]

end ArtinAllFields.EF.Op.KappaSymmetry
