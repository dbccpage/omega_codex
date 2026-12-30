import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.CriticalTwists.DeepLocalComponents
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.DeepCyclotomicTwists.GaussIntegral
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.GammaFactor
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.UnramifiedTwist
noncomputable section
namespace ArtinSoluble.C.Crit.DeepGammaFactors
open Mix Filter Topology Lines
open Z (Twist)
open PadicHodge (Qp Γ epsL)
variable {p : ℕ} [hp : Fact p.Prime] {B : Z.Base p} {t : Typ B} {K : LimitField p} {S : Set (Place p)} {k : GQ → ℤ} {χ θ : Twist K}
  {X : ℕ → GQ → ℂ_[p]} {g : GQ} {s : Γ p} {n : ℕ}

private theorem prod_size {ι : Type} (s : Finset ι) (l : ι → ℤ) : ∏ i ∈ s, Deep.size p n (l i) = √p ^ (-n * ∑ i ∈ s, (2 * l i - 1)) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s h ih => rw [Finset.prod_cons, Finset.sum_cons, ih, Deep.size, ← zpow_add₀ (by simp [hp.1.ne_zero])]; congr 1; ring

section Local
variable {F : IntermediateField ℚ_[p] (PadicAlgCl p)} [FiniteDimensional ℚ_[p] F] {𝒢 : Type} [CommGroup 𝒢] [TopologicalSpace 𝒢] [IsFiniteZpModule p 𝒢]

theorem exists_char (A : Rec.Ab F 𝒢) {μ : Γ p → (Qp p)ˣ} (c : P.IsChar F.fixingSubgroup μ) (pro : ∀ (V : OpenSubgroup (Qp p)ˣ) s, ∃ n, μ s ^ p ^ n ∈ V) :
    ∃ ψ : Rec.Char p 𝒢, ∀ s : F.fixingSubgroup, μ s = ψ (A.gal s) := by
  have := P.PadicPeriodWeights.compactSpace F.fixingSubgroup_isOpen
  have le : A.gal.toMonoidHom.ker ≤ (P.PadicPeriodWeights.hom c).toMonoidHom.ker := fun s (e : A.gal s = 1) => Rec.ClassFieldTheory₂.sep_units _ fun V => by
    let f := (QuotientGroup.mk' V.toSubgroup).comp (P.PadicPeriodWeights.hom c).toMonoidHom
    have cf : Continuous f := QuotientGroup.continuous_mk.comp (map_continuous (P.PadicPeriodWeights.hom c))
    have : Finite f.range := (isCompact_range cf).finite_of_discrete
    have : IsFiniteZpModule p f.range := IsFiniteZpModule.of_isPGroup (by
      rintro ⟨_, g, rfl⟩; exact (pro V g).imp fun n h => Subtype.ext ((QuotientGroup.eq_one_iff _).2 h))
    obtain ⟨ψ, h⟩ := A.gal_univ f.range ⟨f.rangeRestrict, cf.subtype_mk _⟩
    exact (QuotientGroup.eq_one_iff _).1 (congrArg Subtype.val ((DFunLike.congr_fun h s).symm.trans ((congrArg ψ e).trans (map_one ψ))))
  obtain ⟨ψ, h⟩ : ∃ ψ : 𝒢 →* (Qp p)ˣ, ∀ s, ψ (A.gal s) = P.PadicPeriodWeights.hom c s :=
    ⟨A.gal.toMonoidHom.liftOfSurjective A.gal_surj ⟨_, le⟩, A.gal.toMonoidHom.liftOfRightInverse_comp_apply _ _ _⟩
  exact ⟨⟨ψ, (IsQuotientMap.of_surjective_continuous A.gal_surj (map_continuous A.gal)).continuous_iff.2
    ((map_continuous (P.PadicPeriodWeights.hom c)).congr fun s => (h s).symm)⟩, fun s => (h s).symm⟩

theorem exists_root (mu : ∀ s ∈ F.fixingSubgroup, (p : ℤ_[p]) ∣ (cyclotomicCharacter (Qp p) p s.toRingEquiv).1 - 1) : ∃ ζ : F, IsPrimitiveRoot ζ p := by
  obtain ⟨ζ, h⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl p) p
  refine ⟨⟨ζ, (InfiniteGalois.fixedField_fixingSubgroup F).le fun a => ?_⟩, IsPrimitiveRoot.coe_submonoidClass_iff.1 h⟩
  refine (cyclotomicCharacter.spec p (n := 1) a.1.toRingEquiv ζ (by simpa using h.1)).trans ?_
  obtain ⟨d, e⟩ := mu a a.2
  have z : (p : ZMod (p ^ 1)) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 (by simp)
  rw [eq_add_of_sub_eq e, map_add, map_mul, map_natCast, z, zero_mul, zero_add, map_one, ZMod.val_one'' (by simpa using hp.1.ne_one), pow_one]

theorem emb_eq_iff {r s : Γ p} : Rec.emb F r = Rec.emb F s ↔ r⁻¹ * s ∈ F.fixingSubgroup :=
  AlgHom.ext_iff.trans (forall_congr' fun x => ((algebraMap (Qp p) ℂ_[p]).injective.eq_iff (a := r x) (b := s x)).trans
    (eq_comm.trans r.symm_apply_eq.symm))
end Local

theorem out_mem {G : Subgroup GQ} : B.inducedPlace (g : GQ ⧸ G).out ∈ Z.primeOf G (B.inducedPlace g) := by
  obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul G g
  exact ⟨_, inv_mem h.2, by rw [e, B.inducedPlace_mul]⟩

theorem fixed_le (hK : t.Over K) : fixedGrp K ≤ t.k := fun g m => by simpa using hK _ m

theorem finitePrime_P (ht : t.Good) (hK : t.Over K) : Z.IsFinitePlaceSet (fixedGrp K) (B.P false) :=
  (B.isModulus false (S := {v | v.char = p}) ((fixed_le hK).trans ht.le_E)
    ⟨fun a _ v m => by obtain ⟨g, rfl⟩ := B.exists_inducedPlace m; rw [← inv_inv a, ← B.inducedPlace_mul]; exact B.char_inducedPlace _,
      (Set.finite_singleton p).subset (Set.image_subset_iff.2 fun _ h => h)⟩ fun _ h => h).finT

variable (t S k χ) in
def Gam (I J : Set QPlace) (e : ℤ) : Prop := ∀ᶠ n : ℕ in atTop, ∀ θ : Twist K, IsDepth S n θ → ∃ Γ : 𝕌 p, ‖Γ‖ = √p ^ (-n * e) ∧
  ∀ T (ψ : Twist K) v, IsLevel K.toSubgroup T → (∀ w ∈ pPlaces p, TrivOn ψ.toMonoidHom w.D) →
    HasVal t T k (χ * θ * ψ) I v → HasVal t T k (χ * θ * ψ) J (Γ * v)

variable (ht : t.Good) (fixed : IsFixedField K.toSubgroup) (alg : MixedFunctionalEquation.Alg B k χ X) (crit : t.Crit k) (mu : ∀ g ∈ K, (p : ℤ_[p]) ∣ eps p g - 1)
include fixed alg

theorem weightSum_primeOf_eq_sum {F : IntermediateField ℚ_[p] (PadicAlgCl p)} [FiniteDimensional ℚ_[p] F] (hF : ∀ s, s ∈ F.fixingSubgroup ↔ B.loc g s ∈ fixedGrp K)
    {l : Rec.Emb p F → ℤ} (hl : ∀ s, l (Rec.emb F s) = k (g * B.loc g s)) :
    weightSum₃ K k {x | B.inducedPlace x ∈ Z.primeOf (fixedGrp K) (B.inducedPlace g)} = ∑ τ, (2 * l τ - 1) := by
  choose s hs using Zeta.TateFactors.recEmb_surj (K := F)
  have eq : ∀ r s, (↑(g * B.loc g r) : GQ ⧸ fixedGrp K) = ↑(g * B.loc g s) ↔ Rec.emb F r = Rec.emb F s := fun r s => by
    rw [emb_eq_iff, hF, QuotientGroup.eq, ← B.locHom_apply g (_ * _), map_mul, map_inv, mul_inv_rev, mul_assoc, inv_mul_cancel_left,
      B.locHom_apply, B.locHom_apply]
  rw [← finsum_eq_sum_of_fintype, ← finsum_mem_univ]
  refine (finsum_mem_eq_of_bijOn (t := {σ : GQ ⧸ fixedGrp K | B.inducedPlace σ.out ∈ Z.primeOf (fixedGrp K) (B.inducedPlace g)})
    (g := fun σ => 2 * k σ.out - 1) (fun τ => ↑(g * B.loc g (s τ))) ⟨fun τ _ => ?_, fun a _ b _ e => ?_, ?_⟩ fun τ _ => ?_).symm
  · rw [← (B.inducedPlace_eq_iff g _).2 ⟨s τ, rfl⟩]; exact out_mem
  · simpa only [hs] using (eq _ _).1 e
  · rintro σ ⟨h, m, e⟩
    obtain ⟨r, hr⟩ := (B.inducedPlace_eq_iff g (σ.out * h)).1 (by rw [B.inducedPlace_mul, ← e, inv_smul_smul])
    exact ⟨Rec.emb F r, trivial, ((eq _ _).2 (hs _)).trans (by rw [← hr, QuotientGroup.mk_mul_of_mem _ m, QuotientGroup.out_eq'])⟩
  · obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul (fixedGrp K) (g * B.loc g (s τ))
    rw [e, k_mul fixed alg h.2, ← hl, hs]

include ht crit mu

theorem gamma_one {I : Set QPlace} (hI : Z.IsFinitePlaceSet (fixedGrp K) I) (sub : I ⊆ t.conn) (hg : B.inducedPlace g ∉ I) :
    Gam t S k χ I (I ∪ Z.primeOf (fixedGrp K) (B.inducedPlace g)) (weightSum₃ K k {x | B.inducedPlace x ∈ Z.primeOf (fixedGrp K) (B.inducedPlace g)}) := by
  obtain ⟨F, _, eF⟩ := P.Cris.exists_field (B.isOpen_locSub g K)
  have hF : ∀ s, s ∈ F.fixingSubgroup ↔ B.loc g s ∈ fixedGrp K := fun s => by rw [eF]; rfl
  obtain ⟨𝒢, _, _, _, ⟨A⟩⟩ := Rec.exists_ab F B.odd (exists_root fun s m => by rw [← B.eps_dec g]; exact mu _ (eF.le m))
  obtain ⟨z⟩ := P.Disc.nonempty_roots (p := p)
  obtain ⟨U⟩ := Rec.LF.nonempty_unif p F
  obtain ⟨δ, hδ⟩ := exists_char A (μ := lc B χ g) (eF ▸ isChar_lc) fun V s => Rec.ClassFieldTheory₂.exists_pow_mem (alg.pro _) V
  obtain ⟨m, a, e⟩ := (alg.alg.and (lc_eq fixed alg g)).exists
  obtain ⟨l, wl, hl, -⟩ := IsAlg.hasWts A hF z U a (ψ := δ) fun s => by rw [← e s (eF.le s.2), hδ]; rfl
  obtain ⟨C, u, hC, u1, H⟩ := Typ.Good.val_gamma A hF z U ht
  obtain ⟨N, N0, hN⟩ : ∃ N > 0, ∀ θ : Rec.Char p 𝒢, (∃ j, ∀ s, θ (A.gal s) ^ p ^ j = 1) →
      (∀ a ≠ 0, Rec.smooth (Rec.Char.on (δ * θ) A.art) l a = 1) → ∀ s, θ (A.gal s) ^ N = 1 := by
    by_contra! h
    obtain ⟨θ, ⟨j, hj⟩, h1, -⟩ := h 1 one_pos
    obtain ⟨θ', -, h2, s, ne⟩ := h _ (pow_pos hp.1.pos j)
    obtain rfl : θ = θ' := mul_left_cancel (a := δ) (DFunLike.coe_injective (A.artin_dense.equalizer (map_continuous _) (map_continuous _)
      (funext fun a => Units.ext ((algebraMap (Qp p) ℂ_[p]).injective (by
        have := (eq_of_div_eq_one (h1 a a.ne_zero)).trans (eq_of_div_eq_one (h2 a a.ne_zero)).symm
        rwa [Rec.ClassFieldTheory₂.on_unit, Rec.ClassFieldTheory₂.on_unit] at this)))))
    exact ne (hj s)
  rw [weightSum_primeOf_eq_sum fixed alg hF hl]
  filter_upwards [Deep.norm_invGamma A z U wl, order_large B S g mu N0] with n h1 h2 θ dp
  obtain ⟨j, hj⟩ := dp.finite
  have cy : Deep.IsCyc F.fixingSubgroup n (lc B θ g) := eF ▸ isCyc_lc dp
  obtain ⟨ϑ, hϑ⟩ := exists_char A cy.char fun V s => ⟨j, by rw [lc, hj]; exact one_mem _⟩
  have mul : ∀ s : F.fixingSubgroup, (lc B χ g * lc B θ g) s = (δ * ϑ) (A.gal s) := fun s => congrArg₂ (· * ·) (hδ s) (hϑ s)
  have w : Rec.HasIntegerWeights (Rec.Char.on (δ * ϑ) A.art) l := (A.hasWts_iff mul).2 fun s => by
    rw [wt_cyc (B.isOpen_locSub g K) isChar_lc (isCyc_lc dp), wt_lc fixed alg, hl]
  have ne : ∃ a ≠ 0, Rec.smooth (Rec.Char.on (δ * ϑ) A.art) l a ≠ 1 := by
    by_contra! h
    obtain ⟨s, m, ne⟩ := h2 θ dp
    exact ne (by rw [hϑ ⟨s, eF.ge m⟩, hN ϑ ⟨j, fun s => by rw [← hϑ, lc, hj]⟩ h])
  refine ⟨algebraMap ℂ_[p] _ (C * Rec.smooth (Rec.Char.on (δ * ϑ) A.art) l u * Rec.invGamma z U (Rec.smooth (Rec.Char.on (δ * ϑ) A.art) l)), ?_, ?_⟩
  · have : ‖Rec.Char.on (δ * ϑ) A.art u‖ = 1 := by
      obtain ⟨u, rfl⟩ := (norm_ne_zero_iff.1 (u1.trans_ne one_ne_zero)).isUnit
      rw [Rec.ClassFieldTheory₂.on_unit]; exact Rec.Char.norm_toC (δ * ϑ) (A.art u)
    rw [norm_algebraMap', norm_mul, norm_mul, h1 ϑ _ cy hϑ, Rec.smooth, norm_div, this, prod_size]
    simp only [Rec.algChar, norm_prod, norm_zpow, Rec.norm_emb, u1, one_zpow, Finset.prod_const_one, div_one, mul_one, ← mul_assoc, hC, one_mul]
  rintro T ψ v hT tr ⟨Y, aY, lv, lim⟩
  refine ⟨Y, aY, lv, ((Ultra.HasLim.const _).mul lim).congr ?_⟩
  filter_upwards [aY.alg, lv, MixedFunctionalEquation.sq_lev fixed hT, lc_eq fixed aY g] with m a c lev e
  refine (H _ I _ k _ l lev hI (fun v m => lev.above v (Z.char_of_mem_placesOf (sub m))) hg c a crit (fun s => ?_) w ne).symm
  have : lc B (χ * θ * ψ) g s = (δ * ϑ) (A.gal s) * 1 :=
    congrArg₂ (· * ·) (mul s) ((lc_of_mem (χ := ψ) (eF.le s.2)).trans (tr _ (B.place_mem g) _ (B.dec_mem_D g s)))
  rw [← e s (eF.le s.2), this, mul_one]; rfl

theorem gamma (hK : t.Over K) {I : Set QPlace} (hI : Z.IsFinitePlaceSet (fixedGrp K) I) (sub : I ⊆ t.conn) :
    Gam t S k χ I t.conn (weightSum₃ K k {g | B.inducedPlace g ∈ t.conn \ I}) := by
  have := Subgroup.quotient_finite_of_isOpen _ (MixedFunctionalEquation.isOpen_fixed fixed)
  have cf := Zeta.Dist.conn_fin ht (fixed_le hK)
  induction hs : {σ : GQ ⧸ fixedGrp K | B.inducedPlace σ.out ∈ I} using WellFoundedGT.induction generalizing I with | _ s ih
  subst hs
  rcases sub.eq_or_ssubset with rfl | lt
  · exact .of_forall fun n θ _ => ⟨1, by simp [weightSum₃], fun T ψ v _ _ h => by rwa [one_mul]⟩
  obtain ⟨v, m, hg⟩ := Set.exists_of_ssubset lt
  obtain ⟨g, rfl⟩ := B.exists_inducedPlace (Z.char_of_mem_placesOf m)
  have one := gamma_one (S := S) ht fixed alg crit mu hI sub hg
  have le : Z.primeOf (fixedGrp K) (B.inducedPlace g) ⊆ t.conn \ I := by
    rintro _ ⟨a, ha, rfl⟩; exact ⟨cf.stable a ha _ m, fun h => hg (by simpa using hI.stable _ (inv_mem ha) _ h)⟩
  have sub' := Set.union_subset sub fun _ h => (le h).1
  have two := ih {σ | B.inducedPlace σ.out ∈ I ∪ Z.primeOf (fixedGrp K) (B.inducedPlace g)}
    (lt_of_le_not_ge (fun _ => Or.inl) fun h => (le out_mem).2 (@h g (.inr out_mem)))
    (I := I ∪ Z.primeOf (fixedGrp K) (B.inducedPlace g))
    ⟨fun a ha v h => h.imp (hI.stable a ha v) fun ⟨b, hb, e⟩ => ⟨a * b, mul_mem ha hb, by rw [mul_smul, e]⟩,
      cf.finite.subset (Set.image_mono sub')⟩ sub' rfl
  generalize Z.primeOf (fixedGrp K) (B.inducedPlace g) = J at one two le
  have e : weightSum₃ K k {g | B.inducedPlace g ∈ t.conn \ I} = weightSum₃ K k {g | B.inducedPlace g ∈ t.conn \ (I ∪ J)} + weightSum₃ K k {g | B.inducedPlace g ∈ J} := by
    rw [← Set.diff_union_of_subset le, Set.diff_diff]
    exact finsum_mem_union (s := {σ : GQ ⧸ fixedGrp K | B.inducedPlace σ.out ∈ t.conn \ (I ∪ J)}) (t := {σ | B.inducedPlace σ.out ∈ J})
      (Set.disjoint_left.2 fun _ a b => a.2 (.inr b)) (Set.toFinite _) (Set.toFinite _)
  filter_upwards [one, two] with n h1 h2 θ dp
  obtain ⟨a, a1, a2⟩ := h1 θ dp
  obtain ⟨b, b1, b2⟩ := h2 θ dp
  refine ⟨b * a, by rw [norm_mul, a1, b1, e, mul_add, zpow_add₀ (by simp [hp.1.ne_zero])], fun T ψ v hT tr h => ?_⟩
  rw [mul_assoc b]; exact b2 T ψ _ hT tr (a2 T ψ v hT tr h)

end ArtinSoluble.C.Crit.DeepGammaFactors
