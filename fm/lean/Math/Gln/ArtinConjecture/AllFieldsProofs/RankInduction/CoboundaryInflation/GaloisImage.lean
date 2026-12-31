import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.CoboundaryInflation.Diagonalisation
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Unobstructedness
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Levels
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CoboundaryInflationAlgebra
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.Gal ArtinAllFields.Gal.Det ArtinSoluble ArtinSoluble.CA Filter IsLocalRing Ideal.Quotient ArtinAllFieldsProofs.TwoBlockLinking
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n : ℕ}
  {𝔶 : Ideal (𝒰 O D.K n)} [𝔶.IsPrime]

variable (D) in
def gam : Subgroup D.K.G := D.Γ.comap D.K.G.subtype

theorem mem_gam {g : D.K.G} : g ∈ gam D ↔ (g : 𝔾 p) ∈ D.Γ := Iff.rfl

theorem gam_normal : (gam D).Normal :=
  ⟨fun x hx g => D.galois_Γ.conj_mem _ (D.K_le_F g.2) _ hx⟩

theorem toKap_eq_zero {r : 𝒰 O D.K n} : toKap 𝔶 r = 0 ↔ r ∈ 𝔶 := by
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  exact map_eq_zero_iff _ (IsFractionRing.injective (𝒰 O D.K n ⧸ 𝔶) (Kap 𝔶))

theorem charP_kap (h : IsBase A 𝔶) : CharP (Kap 𝔶) p := by
  obtain ⟨S, hS⟩ := h.level
  have hp : algebraMap O (𝒰 O D.K n) (p : O) ∈ 𝔶 :=
    hS <| Ideal.mem_sup_left <| Ideal.mem_sup_right <| Ideal.subset_span
      (Cond.Eqn.modp (p : O) trivial (IsScal.p_mem (p := p)))
  refine (CharP.charP_iff_prime_eq_zero Fact.out).2 ?_
  simpa using toKap_eq_zero.2 hp

theorem xRep_y (h : IsBase A 𝔶) {S : D.K.Lev} (hs : sols O n S ≤ 𝔶) (g : D.K.G) (i l : Fin (n + 1)) :
    (xRep h hs g).y i l = toKap 𝔶 (((uS O D.K n).x g).y i l) := rfl

theorem sub_one_mem (g : D.K.G) (i : Fin (n + 1)) : ((uS O D.K n).x g).y i i - 1 ∈ maximalIdeal (𝒰 O D.K n) := by
  simpa [uS, Sol.of, ElementCoordinate.of] using Ser.X_mem (O := O) (SCo.x (F := D.K) g (ElementCoordinate.y i i))

theorem eig_inj (g : D.K.G) {N : ℕ} (hN : ¬ p ∣ N) (i l : Fin (n + 1))
    (e : toKap 𝔶 (((uS O D.K n).x g).y i i) ^ N = toKap 𝔶 (((uS O D.K n).x g).y l l) ^ N) :
    toKap 𝔶 (((uS O D.K n).x g).y i i) = toKap 𝔶 (((uS O D.K n).x g).y l l) := by
  set a := ((uS O D.K n).x g).y i i
  set b := ((uS O D.K n).x g).y l l
  have hu : IsUnit (N : ℤ_[p]) := by
    rw [PadicInt.isUnit_iff]
    refine (PadicInt.norm_le_one _).eq_or_lt.resolve_right fun h => hN ?_
    exact Int.natCast_dvd_natCast.1 ((PadicInt.norm_int_lt_one_iff_dvd _).1 (by simpa using h))
  have huN : IsUnit (N : 𝒰 O D.K n) := by simpa using hu.map ((algebraMap O (𝒰 O D.K n)).comp (padicIntHom p O))
  set G : 𝒰 O D.K n := ∑ j ∈ Finset.range N, a ^ j * b ^ (N - 1 - j)
  have ra : residue _ a = 1 := by
    rw [← sub_eq_zero, ← map_one (residue (𝒰 O D.K n)), ← map_sub]
    exact (residue_eq_zero_iff _).2 (sub_one_mem g i)
  have rb : residue _ b = 1 := by
    rw [← sub_eq_zero, ← map_one (residue (𝒰 O D.K n)), ← map_sub]
    exact (residue_eq_zero_iff _).2 (sub_one_mem g l)
  have hG : IsUnit G := by
    rw [← residue_ne_zero_iff_isUnit]
    simp only [G, map_sum, map_mul, map_pow, ra, rb, one_pow, mul_one, Finset.sum_const, Finset.card_range, nsmul_one]
    rw [← map_natCast (residue (𝒰 O D.K n))]
    exact (residue_ne_zero_iff_isUnit _).2 huN
  have := congrArg (toKap 𝔶) (geom_sum₂_mul a b N)
  rw [map_mul, map_sub, map_sub, map_pow, map_pow, e, sub_self, mul_eq_zero] at this
  exact sub_eq_zero.1 (this.resolve_left (hG.map (toKap 𝔶)).ne_zero)

theorem span_gam (h : IsBase A 𝔶) {S : D.K.Lev} (hs : sols O n S ≤ 𝔶) :
    Submodule.span (Kap 𝔶) (Set.range ((xRep h hs).comp (gam D).subtype)) = ⊤ := by
  haveI := charP_kap h
  set X := xRep h hs
  set W := Submodule.span (Kap 𝔶) (Set.range (X.comp (gam D).subtype)) with hW
  have hone : (1 : MatrixVectorAlgebra n (Kap 𝔶)) ∈ W := Submodule.subset_span ⟨1, map_one _⟩
  have hm : W * W ≤ W := by
    rw [hW, Submodule.span_mul_span]
    refine Submodule.span_mono ?_
    rintro _ ⟨_, ⟨g, rfl⟩, _, ⟨g', rfl⟩, rfl⟩
    exact ⟨g * g', map_mul _ _ _⟩
  refine MatrixVectorAlgebra.eq_top hm ?_
  set N := D.L₀.toSubgroup.relIndex D.F.toSubgroup with hN
  have hpow : ∀ g : D.K.G, D.K.ε g = 1 → g ^ N ∈ gam D := by
    intro g hg
    have : (D.L₀.toSubgroup.subgroupOf D.F.toSubgroup).Normal := ⟨fun x hx a => D.galois.conj_mem a a.2 x hx⟩
    have := (D.L₀.toSubgroup.subgroupOf D.F.toSubgroup).pow_index_mem (⟨g, D.K_le_F g.2⟩ : D.F.toSubgroup)
    refine mem_gam.2 ((Setting.mem_Γ D).2 ⟨?_, ?_⟩)
    · simpa [hN, Subgroup.relIndex, Subgroup.mem_subgroupOf] using this
    · have e : eps p (g : 𝔾 p) = 1 := hg
      simp [e]
  have hsub : ∀ g : D.K.G, D.K.ε g = 1 → (X g).y ∈ W.map MatrixVectorAlgebra.yL := by
    intro g hg
    obtain ⟨F, hF⟩ := exists_root (p := p) (X g) N D.coprime
      (fun i => ((isUnit_rep X g).map (dg i)).ne_zero) fun i l e => eig_inj g D.coprime i l e
    refine ⟨_, ?_, hF⟩
    rw [Polynomial.aeval_eq_sum_range]
    refine sum_mem fun m _ => W.smul_mem _ ?_
    rw [← map_pow, ← map_pow]
    exact Submodule.subset_span ⟨⟨_, (gam D).pow_mem (hpow g hg) m⟩, rfl⟩
  obtain ⟨u, hu, hy⟩ := h.spans
  let φ := toKap 𝔶
  have hmap : ∀ z ∈ Submodule.span (𝒰 O D.K n) (Set.range fun g : D.K.ε.ker => ((uS O D.K n).x g).y) ⊔
      𝔶 • (⊤ : Submodule (𝒰 O D.K n) (Mat n (𝒰 O D.K n))), z.map φ ∈ W.map MatrixVectorAlgebra.yL := by
    intro z hz
    obtain ⟨z₁, hz₁, z₂, hz₂, rfl⟩ := Submodule.mem_sup.1 hz
    rw [Matrix.map_add _ (map_add φ)]
    clear hz
    refine add_mem ?_ ?_
    · induction hz₁ using Submodule.span_induction with
      | mem x hx => obtain ⟨g, rfl⟩ := hx; exact hsub g g.2
      | zero => simp
      | add x y _ _ hx hy => rw [Matrix.map_add _ (map_add φ)]; exact add_mem hx hy
      | smul r x _ hx =>
        rw [show (r • x).map φ = φ r • x.map φ by ext; simp]
        exact Submodule.smul_mem _ _ hx
    · refine Submodule.smul_induction_on hz₂ (fun r hr x _ => ?_) fun x y hx hy => ?_
      · rw [show (r • x).map φ = 0 by ext; simp [φ, toKap_eq_zero.2 hr]]
        exact zero_mem _
      · rw [Matrix.map_add _ (map_add φ)]; exact add_mem hx hy
  refine top_unique fun Y _ => ?_
  rw [Matrix.matrix_eq_sum_single Y]
  refine sum_mem fun i _ => sum_mem fun l _ => ?_
  have := hmap _ (hy (Matrix.single i l 1) Submodule.mem_top)
  have hu' : φ u ≠ 0 := fun e => hu (toKap_eq_zero.1 e)
  have e : Matrix.single i l (Y i l) =
      (Y i l * (φ u)⁻¹) • (u • Matrix.single i l (1 : 𝒰 O D.K n)).map φ := by
    ext a c
    simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, apply_ite φ, map_zero]
    split_ifs
    · field_simp
    · rfl
  rw [e]
  exact Submodule.smul_mem _ _ this

theorem exists_frob (h : IsBase A 𝔶) {S : D.K.Lev} (hs : sols O n S ≤ 𝔶) :
    ∃ g : D.K.G, g ∈ gam D ∧ ∀ a b : Fin (n + 1) → ℕ, a ≠ b →
      ∏ i, (xRep h hs g).y i i ^ a i ≠ ∏ i, (xRep h hs g).y i i ^ b i := by
  obtain ⟨L, hL⟩ := h.level
  have ht : ∀ j, (uS O D.K n).t j ∈ 𝔶 := fun j =>
    hL <| Ideal.mem_sup_left <| Ideal.mem_sup_right <| Ideal.subset_span (Cond.Eqn.zero j (Set.mem_univ _))
  obtain ⟨v, hv, hvS, -, -⟩ := far_frob (A := A) S (U := Set.univ) isOpen_univ (fun _ _ _ => trivial)
    (fun _ _ _ _ => trivial) ⟨1, trivial, map_one _⟩
  refine ⟨frob v, mem_gam.2 (A.split _ hv (ArtinAllFields.Gal.frob_mem v)), fun a b hab e => ?_⟩
  have : IsCNL (𝒰 O D.K n ⧸ 𝔶) := isCNL_of_surjective_of_nontrivial (factor hs) (factor_surjective hs)
  have : IsLocalRing (𝒰 O D.K n ⧸ 𝔶) := IsCNL.isLocalRing
  have : IsLocalHom (mkₐ O 𝔶) :=
    ⟨(IsLocalHom.of_surjective (Ideal.Quotient.mk 𝔶) mk_surjective).map_nonunit⟩
  let P := (uS O D.K n).map (mkₐ O 𝔶)
  have hP : IsSol S P := (sols_le_ker (mkₐ O 𝔶)).1 (hs.trans (mkₐ_ker O 𝔶).ge)
  have t0 : P.t = 0 := funext fun j => eq_zero_iff_mem.2 (ht j)
  let m : (Fin (n + 1) → ℕ) → D.K.G → 𝒰 O D.K n ⧸ 𝔶 := fun c g => ∏ l, (P.x g).y l l ^ c l
  have m1 : ∀ c, m c 1 = 1 := fun c => by simp [m, hP.rep.one]
  have mmul : ∀ c g g', m c (g * g') = m c g * m c g' := fun c g g' => by
    simp [m, hP.rep.mul, t0, triangularAlgebraMul_zero_apply_diag, mul_pow, Finset.prod_mul_distrib]
  let H : Subgroup D.K.G :=
    { carrier := {g | m a g = m b g}
      one_mem' := by simp [m1]
      mul_mem' := fun {g g'} (e : m a g = m b g) (e' : m a g' = m b g') => by
        show m a (g * g') = m b (g * g')
        rw [mmul, mmul, e, e']
      inv_mem' := fun {g} (e : m a g = m b g) => by
        show m a g⁻¹ = m b g⁻¹
        have u : ∀ c, m c g⁻¹ * m c g = 1 := fun c => by rw [← mmul, inv_mul_cancel, m1]
        exact left_inv_eq_right_inv (u a) (by rw [e, mul_comm]; exact u b) }
  have hy : ∀ l, IsCont (𝒰 O D.K n ⧸ 𝔶) fun g => (P.x g).y l l := fun l =>
    ((hP.rep.cont (.y l l)).add (IsCont.const 1)).congr fun g => by simp [ElementCoordinate.val]
  have hpow : ∀ l (c : ℕ), IsCont (𝒰 O D.K n ⧸ 𝔶) fun g => (P.x g).y l l ^ c := by
    intro l c
    induction c with
    | zero => exact (IsCont.const 1).congr fun g => by simp
    | succ c ih => exact (ih.mul (hy l)).congr fun g => by rw [pow_succ]
  have hc : ∀ c, IsCont (𝒰 O D.K n ⧸ 𝔶) (m c) := fun c => IsCont.prod _ fun l _ => hpow l (c l)
  have cl : IsClosed (H : Set D.K.G) := by
    rw [← isOpen_compl_iff, isOpen_iff_eventually]
    intro g hg
    obtain ⟨N, -, -, c⟩ := hc a
    obtain ⟨N', -, -, c'⟩ := hc b
    have hg' : m a g - m b g ≠ 0 := sub_ne_zero.2 hg
    obtain ⟨k, hk⟩ : ∃ k, m a g - m b g ∉ maximalIdeal (𝒰 O D.K n ⧸ 𝔶) ^ k := by
      by_contra! hall
      exact hg' ((IsCNL.isAdicComplete (R := 𝒰 O D.K n ⧸ 𝔶)).toIsHausdorff.haus _ fun k => by
        rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]; exact hall k)
    filter_upwards [c k g, c' k g] with g' e e' (eq : m a g' = m b g')
    rw [ringJacobson_eq_maximalIdeal] at e e'
    have le : ∀ M : Submodule (𝒰 O D.K n ⧸ 𝔶) (𝒰 O D.K n ⧸ 𝔶), maximalIdeal _ ^ k • M ≤ maximalIdeal _ ^ k :=
      fun M => le_trans (Submodule.smul_mono le_rfl le_top) (by rw [smul_eq_mul, Ideal.mul_top])
    refine hk ?_
    convert Ideal.sub_mem _ (le _ e') (le _ e) using 1
    rw [eq]; ring
  have emap : ∀ c g, ∏ i, (xRep h hs g).y i i ^ c i = algebraMap (𝒰 O D.K n ⧸ 𝔶) (Kap 𝔶) (m c g) := fun c g => by
    simp only [m, map_prod, map_pow, xRep_y]; rfl
  have hf : frob v ∈ H := by
    rw [emap, emap] at e
    exact IsFractionRing.injective (𝒰 O D.K n ⧸ 𝔶) (Kap 𝔶) e
  have hd := deep_of_mem hv
  have hw : ¬ Wild v := hd.not_wild
  have htau : tau v ∈ H := by
    have e1 : (P.x (tau v)).y = 1 := by
      rw [hP.chart ⟨v, hw⟩, hP.η_zero ⟨v, hw⟩ hvS]
      simp [orderPolyShift]
    show m a (tau v) = m b (tau v)
    simp [m, e1]
  obtain ⟨g, hgD, hg⟩ := h.indep v hv hab
  have key := hd.marked.toIsOver.D_le (K := D.K.K) (H := H.map D.K.G.subtype)
    (D.K.K.isClosed.isClosedEmbedding_subtypeVal.isClosedMap _ cl) ⟨_, htau, rfl⟩ ⟨_, hf, rfl⟩ ⟨hgD, g.2⟩
  obtain ⟨g', hg', e'⟩ := key
  cases Subtype.ext e'
  apply hg
  rw [← eq_zero_iff_mem, map_sub, sub_eq_zero]
  have eg : m a g = m b g := hg'
  simpa [m, P] using eg

end ArtinAllFieldsProofs.CoboundaryInflationAlgebra
