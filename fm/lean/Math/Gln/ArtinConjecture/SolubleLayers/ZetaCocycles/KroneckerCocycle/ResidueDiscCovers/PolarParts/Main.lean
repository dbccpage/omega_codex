import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.ResidueDiscCovers.PolarParts.Jets
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.ResidueDiscCovers.CoverDensity
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Fraction.SimpleZeroParameters
noncomputable section
open NumberField Filter Topology Set Asymptotics ComplexEmbedding
open scoped Matrix Real ComplexOrder
open ArtinSoluble.C.Rec (Disc)
namespace ArtinSoluble.Z.K.ResidueDiscCover.PolarPartNumerator
open CMTypeData.TowerAvatar
variable {k : Type} [Field k] [NumberField k] {p : ℕ} [Fact p.Prime] {X : CMTypeData k p} {n : Type} [Fintype n] [DecidableEq n]
  {𝔾 : Grp k p} {Y : CoverType 𝔾 X.ι X.Φ X.conn} {ev : AuxiliaryCoverData 𝔾} {L : Submodule ℤ (n × X.Φ → ℂ)} {V : Set (n × X.Φ → ℂ)} {U Z S : Set (n → Af k)}

theorem exists_zeta (c : Ch X V U) (t : tors L = X.M n) (af : IsAff L V) (j : n × X.Φ) : ∃ ζ : natAlg (X.M n) V,
    (∀ z ∈ V, ∀ l ∈ L, ζ.1 (z + l) = ζ.1 z + star (l j)) ∧ ∀ g : natAlg (X.M n) V, IsReg L V g →
      IsSecondKindAvatar X V U (g + ζ).1 (fun z => star (z j)) (X.padicAvatar₂ (g + ζ).1) (X.Ω j.2 / X.ι (2 * π * Complex.I)) := by
  obtain ⟨H, pol, θ, m, eU⟩ := id af
  have ne : ∀ z ∈ V, θ z ≠ 0 := fun _ a => eU.subset a
  obtain ⟨v, hv⟩ : ∃ v, ∀ l, π * herm H v l = star (l j) := ⟨(π : ℂ)⁻¹ • H⁻¹ j, fun l => by
    rw [herm_smul_left, mul_inv_cancel_left₀ (by simp)]
    change (H⁻¹ *ᵥ H *ᵥ star l) j = _
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ pol.pos.det_pos.ne'.isUnit, Matrix.one_mulVec]; rfl⟩
  obtain ⟨ζ, hζ⟩ : ∃ ζ : natAlg (X.M n) V, ∀ z, ζ.1 z = fderiv ℂ θ z v / θ z :=
    ⟨⟨_, Algebra.subset_adjoin ⟨L, t, .inr ⟨H, pol, θ, m, v, fun z a => ⟨ne z a, rfl⟩⟩⟩⟩, fun _ => rfl⟩
  have pe : ∀ z ∈ V, ∀ l ∈ L, ζ.1 (z + l) = ζ.1 z + star (l j) := fun z hz l hl => by
    rw [hζ, hζ, Fr.der_period m hl, theta_add_period m hl, hv]; field_simp [ne z hz]
  have q : IsSecondKindIntegral X V ζ fun z => star (z j) := ⟨L, H, t, pol, θ, m, _, Fr.analyticAt_fderiv_theta m v,
    fun l hl z => by simp only [Fr.der_period m hl, theta_add_period m hl, hv]; ring, fun z hz => ⟨ne z hz, hζ z⟩⟩
  obtain ⟨L', t', d, rfl, rfl⟩ := id c
  refine ⟨ζ, pe, fun g r => ⟨c, by simpa [Pi.add_def] using (isSecondKindIntegral_zero_iff_regular.2 ⟨L, t, r⟩).add 1 q, CMTypeData.isLimit_tube_avatar t' d (g + ζ).2, fun y hy => ?_⟩⟩
  have P : IsPoly L (g + ζ).1 (emb X.Φ y) (.C ((g + ζ).1 (emb X.Φ y) - star (emb X.Φ y j)) + .X j) := fun l hl => by
    simp [pe _ (c.mem hy) l hl, r.periodic hl (c.mem hy) ((af.add_mem_iff hl).2 (c.mem hy))]; ring
  rw [CMTypeData.avatar_co_eq_padicAvatarAtRational t' d (g + ζ).2 ((CMTypeData.co_mem_tube t' d y).1 hy), P.padicAvatarAtRational_eq_eval t, map_add, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', pt]

theorem std_mem (h : IsUnif X Y ev) (hZ : X.IsFin Z) {a} (st : FrCM.IsStd X Z L S V a) (c : Ch X V U) {y} (hy : y ∈ Z ∩ zeroAt X.conn)
    (hU : y ∈ U) (j) : (zco X Y · j) ∈ (𝔾.ProductDisc n).ideal fun i => ev n fun x => X.padicAvatar₂ (a i) (y + x) := by
  obtain ⟨l, c', o⟩ := ((c.translate y).and (eventually_all.2 fun i => c.on_translate ⟨L, st.tors, st.reg i⟩ y)).exists
  have h0 : 0 ∈ (y + ·) ⁻¹' U := by simpa
  have sy := h.isSys hZ st.param hy
  simp only [fun i => (o i).ev_eq h h0] at sy ⊢
  obtain ⟨s, e, li⟩ := st.simple
  have hs (x) (hx : x ∈ s) := (Set.ext_iff.1 e x).2 ⟨x, hx, by simp⟩
  refine zco_mem_avatar_ideal h c' h0 (fun i => isSecondKindIntegral_zero_iff_regular.1 (o i).reg) sy (fun z hz z0 => ?_) (fun L' t' => ?_) j
  · obtain ⟨x, hx, m⟩ := e.le (st.zeros.ge ⟨hz, z0⟩)
    convert li x hx using 2 with i
    have : (fun w => a i (w + (emb X.Φ l + z - x))) =ᶠ[𝓝 x] a i := (st.aff.isOpen.eventually_mem (st.zeros.le (hs x hx)).1).mono
      fun w hw => (st.reg i).periodic m hw ((st.aff.add_mem_iff m).2 hw)
    rw [← this.fderiv_eq, fderiv_comp_add_right, fderiv_comp_add_left, add_sub_cancel]
  · have le : L ⊔ .span ℤ (insert (emb X.Φ l) s) ≤ LinearMap.range (emb X.Φ).toIntLinearMap := sup_le (fun x hx => st.tors.le (mem_tors hx))
      (Submodule.span_le.2 (insert_subset ⟨l, rfl⟩ fun x hx => (hs x hx).imp fun _ => And.right))
    obtain ⟨m, m0, H⟩ := exists_nsmul_le (st.aff.choose_spec.1.lat.fg.sup (Submodule.fg_span (s.finite_toSet.insert (emb X.Φ l))))
      fun x hx => t'.ge (le hx)
    refine ⟨m, m0, fun z hz z0 => H z ?_⟩
    obtain ⟨x, hx, m⟩ := e.le (st.zeros.ge ⟨hz, z0⟩)
    exact Submodule.mem_sup.2 ⟨_, m, _, sub_mem (Submodule.subset_span (.inr hx)) (Submodule.subset_span (.inl rfl)), by simp⟩

variable (𝔾) in
theorem mor_proj (i : n) : (𝔾.ProductDisc n).IsMor 𝔾.D ⊤ (· i) := fun j b => by
  convert Disc.T_mem (D := 𝔾.ProductDisc n) (R := ⊤) ((ix k n).symm ⟨i, j⟩) b using 2 with x
  exact (congrArg (fun s : Σ _ : n, Fin _ => 𝔾.D.T (x s.1) s.2 b) ((ix k n).apply_symm_apply ⟨i, j⟩)).symm

variable (Y) in
def van (r : ℕ) (a : zeroAt (n := n) X.connᶜ) : Ideal (𝔾.ProductDisc n).hol where
  carrier := {g | Sm Y r fun x => g.1 (pts X Y a + x)}
  zero_mem' := isBigO_zero _ _
  add_mem' := IsBigO.add
  smul_mem' c g h := by
    have m : (𝔾.ProductDisc n).IsMor (𝔾.ProductDisc n) ⊤ (pts X Y a + ·) := fun i => (𝔾.add_mor.mono le_top).comp
      (Disc.IsMor.prod (φ := fun _ => pts X Y a (ix k n i).1) (fun _ _ => Disc.ReciprocityFractions.cmem _) (mor_proj 𝔾 (ix k n i).1)) (ix k n i).2
    exact ((bdd (m.comp_mem c.2)).mul h).congr_right fun _ => one_mul _

variable (Y) in
theorem kill (m : Fin (dim k n) → ℕ) (hm : ∀ i, m i ≠ 0) : ∀ᶠ r in atTop, ∀ (g : (𝔾.ProductDisc n).hol) Ψ, IsLocallyConstant Ψ → HasCompactSupport Ψ →
    (∀ a, Ψ a ≠ 0 → Ideal.Quotient.mk (van Y r a) g = 0) → (𝔾.ProductDisc n).frac (fun i => logs X Y i ^ m i) (pts X Y) Ψ g 1 = 0 := by
  choose e he using fun i => Nat.exists_eq_add_one_of_ne_zero (hm i)
  filter_upwards [eventually_ge_atTop (∑ i, (e i + 1) + 1)] with r hr g Ψ h1 h2 H
  obtain ⟨s, rfl⟩ := exists_add_of_le hr
  simp only [he]
  exact frac_eq_zero Y g.2 h1 h2 e fun a ha => IsBigO.trans (Ideal.Quotient.eq_zero_iff_mem.1 (H a ha))
    (((isBigO_refl _ _).mul ((isBigO_pi.2 fun i => bdd (g := logs X Y i) (q_mem Y _ _)).norm_left.pow s)).congr (fun _ => (pow_add ..).symm) (by simp))

variable (X) in
def lam (σ : X.Φ) : ℂ_[p] := -(padicEmb X.ι σ X.b.val / X.Ω σ)
variable (X) in
def nu (σ : X.Φ) : ℂ_[p] := X.Ω σ / X.ι (2 * π * Complex.I) * padicEmb X.ι (conjugate σ.1) X.b.val

variable (X) in
theorem b_ne (σ) : padicEmb X.ι σ X.b.val ≠ 0 := let ⟨e, h, _⟩ := exists_ringHom_padicEmb_algebraMap X.ι σ; h ▸ (X.b.isUnit.map e).ne_zero

set_option maxHeartbeats 800000 in
theorem disc (h : IsUnif X Y ev) (hZ : X.IsFin Z) {a : n × X.Φ → natAlg (X.M n) V} (st : FrCM.IsStd X Z L S V fun i => a (X.ord n i))
    (c : Ch X V U) {φ : (n → Af k) → ℂ} (hφ : IsLocallyConstant φ) (φ0 : ∀ x ∉ S, φ x = 0) (e e' : n × X.Φ → ℕ) :
    ∀ᶠ r in atTop, ∀ (Φ : natAlg (X.M n) V) (t ξ : n × X.Φ → natAlg (X.M n) V) (B : Matrix _ _ (natAlg (X.M n) V)),
      Φ ∈ Fr.RegularSubalgebra _ st.aff → (∀ j, t j ∈ Fr.RegularSubalgebra _ st.aff) → (∀ i j, B i j ∈ Fr.RegularSubalgebra _ st.aff) →
      (∀ j, IsSecondKindAvatar X V U (ξ j).1 (fun z => star (z j)) (X.padicAvatar₂ (ξ j).1) (X.Ω j.2 / X.ι (2 * π * Complex.I))) →
      (∀ l, X.co l ∈ S → Jet r (emb X.Φ l) Φ (fun _ => φ (X.co l)) ∧ (∀ j, Jet r (emb X.Φ l) (t j) (· j)) ∧
        (∀ j, Jet r (emb X.Φ l) (ξ j).1 fun _ => star (emb X.Φ l j)) ∧
        ∀ i, Jet r (emb X.Φ l) (a i ^ (∑ j, e j + 1) - ∑ j, B i j * t j ^ (e j + 1)).1 fun _ => 0) →
      ∀ y ∈ Z ∩ zeroAt X.conn, y ∈ U → ∀ s : ℂ, (∏ j, lam X j.2 ^ (e j + 1)) •
        sym ev (X.padicAvatar₂ (s • ((Φ * ∏ j, ξ j ^ e' j) * B.det)).1) (fun i => X.padicAvatar₂ ((a (X.ord n i)).1 ^ (∑ j, e j + 1))) y =
        X.ι s • (∏ j, nu X j.2 ^ e' j) • (𝔾.ProductDisc n).frac (fun i => logs X Y i ^ (e (X.ord n i) + 1)) (pts X Y) (fun a => X.ι (φ (y + a.1)))
          (fun x => ∏ j : n × X.Φ, (padicEmb X.ι (conjugate j.2.1) (y j.1) + Y.q (conjugate j.2.1) (x j.1)) ^ e' j) 1 := by
  generalize ∑ j, e j = R
  filter_upwards [kill Y (fun i => e (X.ord n i) + 1) (by simp), eventually_ge_atTop 2,
    kill Y (fun i => (e (X.ord n i) + 1) * (2 * ∑ _ : Fin (dim k n), R + 1 + 1)) (by simp)] with r k1 r2 k2 Φ t ξ B rΦ rt rB oξ J y hy hU s
  have ra : ∀ j, a j ∈ Fr.RegularSubalgebra _ st.aff := (X.ord n).surjective.forall.2 st.reg
  obtain ⟨E, e1, e2, -⟩ := exists_hom h c hU
  obtain ⟨K, hK⟩ : ∃ K : ℂ_[p] →+* (𝔾.ProductDisc n).hol, ∀ c, (K c).1 = fun _ => c := ⟨(Pi.constRingHom _ _).codRestrict _ Disc.ReciprocityFractions.cmem, fun _ => rfl⟩
  let q (σ) (i : n) : (𝔾.ProductDisc n).hol := ⟨_, q_mem Y σ i⟩
  have sh (G b x) : (E G).1 (pts X Y b + x) = ev n (fun x => X.padicAvatar₂ G.1 (y + b.1 + x)) x := by
    obtain ⟨L', t', d, rfl, rfl⟩ := id c
    simpa only [e1, add_comm _ y, add_assoc] using (h.shift (c.tube.translate y) (by simpa) ((CMTypeData.isLimit_tube_avatar t' d G.2).translate y) b x).symm
  have h0 (b : zeroAt (n := n) X.connᶜ) : 0 ∈ (y + b.1 + ·) ⁻¹' U := by simpa using c.tube.add_mem hU b.2
  have tay (b : zeroAt (n := n) X.connᶜ) {G} (rG : G ∈ Fr.RegularSubalgebra _ st.aff) (P : MvPolynomial _ ℂ) (g : (𝔾.ProductDisc n).hol)
      (j : ∀ᶠ l in fl X (y + b.1), Jet r (emb X.Φ l) G.1 (P.eval ·)) (e : ∀ x, P.eval₂ X.ι (zco X Y x) = g.1 (pts X Y b + x)) :
      Ideal.Quotient.mk (van Y r b) (E G) = Ideal.Quotient.mk _ g := by
    obtain ⟨l, j, o⟩ := (j.and (c.on_translate ⟨L, st.tors, rG⟩ _)).exists
    exact Ideal.Quotient.eq.2 ((o.taylor h (h0 b) rfl r P j).congr_left fun x => by rw [← sh, e]; rfl)
  let W : Set (zeroAt (n := n) X.connᶜ) := {b | y + b.1 ∈ S}
  have W1 : IsClopen W := IsClopen.preimage ⟨st.compact.isClosed, st.isOpen⟩ (continuous_subtype_val.const_add y)
  have W2 : IsCompact W := by
    refine ((Homeomorph.addLeft y).isClosedEmbedding.comp (IsClosed.isClosedEmbedding_subtypeVal ?_)).isCompact_preimage st.compact
    simp only [zeroAt, setOf_forall]
    exact isClosed_iInter fun i => isClosed_biInter fun w _ => isClosed_eq ((Ad.continuous_ev w).comp (continuous_apply i)) continuous_const
  have J' {b} (hb : b ∈ W) := ((st.isOpen.eventually_mem (x := y + b.1) hb).comap X.co).mono J
  have sy : (𝔾.ProductDisc n).IsSys fun i => (E (a (X.ord n i)) ^ (R + 1)).1 := by simpa [e1] using (h.isSys hZ st.param hy).pow fun _ => R + 1
  let f (j : n × X.Φ) := q j.2 j.1 ^ (e j + 1)
  have zs : (𝔾.ProductDisc n).IsZeros (fun i => (f (X.ord n i)).1) (pts X Y) := (Y.zeros n (X.ord n)).pow (k := fun i => e (X.ord n i) + 1) (by simp)
  have ok := Disc.Sym.fractionHypotheses_indicator zs W1 W2 (one_mem _)
  have A1 := Disc.Sym.compare ((Matrix.of fun i j => K (lam X j.2 ^ (e j + 1)) * E.mapMatrix B i j).submatrix (X.ord n) (X.ord n))
    sy zs W1 W2 ?zero (∑ _ : Fin (dim k n), R) ?pow ?mat
  case zero =>
    intro b z
    show y + b.1 ∈ S
    refine st.compact.isClosed.mem_of_tendsto (b := fl X (y + b.1)) tendsto_comap ?_
    filter_upwards [c.translate (y + b.1), eventually_all.2 fun i => c.on_translate ⟨L, st.tors, st.reg i⟩ (y + b.1)] with l c' o
    have h1 := X.co.map_zero.symm ▸ h0 b
    refine (X.emb_injective.mem_set_image (s := X.co ⁻¹' S)).1 (st.zeros.ge ⟨by simpa using c'.mem h1, fun i => ?_⟩)
    have := ev_pts h (c.tube.translate y) (by simpa) ((c.on ⟨L, st.tors, st.reg i⟩).lim.translate y) b
    simp only [add_comm _ y, ← e1] at this
    simpa [← this, show (E (a (X.ord n i))).1 (pts X Y b) = 0 by simpa using z i] using ((o i).eq 0 h1).symm
  case pow =>
    have m (j) : f j ∈ Fr.sp fun i => E (a (X.ord n i)) := by
      have u : lam X j.2 ≠ 0 := by simp [lam, b_ne, X.Ω_ne_zero]
      refine Ideal.pow_mem_of_mem _ ((Ideal.unit_mul_mem_iff_mem _ (u.isUnit.map K)).1 (Disc.Sym.mem_span.2 ?_)) _ (by simp)
      simp only [e1, Subring.coe_mul, hK]; exact std_mem h hZ st c hy hU j
    obtain ⟨A, hA⟩ := exists_pow_mat (fun i => m (X.ord n i)) fun _ => R
    exact fun i => Fr.mem_spanRange_iff.2 ⟨A i, congrFun hA i⟩
  case mat =>
    intro i
    simp only [pow_mul] at k2
    refine k2 _ _ ok.smooth ok.compact fun b hb => ?_
    have J := J' (mem_of_indicator_ne_zero hb)
    have t1 (j) := tay b (rt j) (.X j) (K (lam X j.2) * q j.2 j.1) (J.mono fun _ h => by simpa using h.2.1 j)
      (by simp [hK, q, zco, lam, pts, Y.q_smul, Y.q_v])
    have t2 (i) := tay b (G := a i ^ (R + 1) - ∑ j, B i j * t j ^ (e j + 1))
      (sub_mem (pow_mem (ra i) _) (sum_mem fun j _ => mul_mem (rB i j) (pow_mem (rt j) _))) 0 0
      (J.mono fun _ h => by simpa only [map_zero] using h.2.2.2 i) (by simp)
    refine .trans ?_ ((t2 (X.ord n i)).trans (map_zero _))
    simp only [← (X.ord n).sum_comp, Matrix.mulVec, dotProduct, map_sub, map_sum, map_pow, map_mul, t1, f, Matrix.submatrix_apply,
      Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply, sub_right_inj]
    exact Finset.sum_congr rfl fun _ _ => by ring
  let u (j : n × X.Φ) := K (padicEmb X.ι (conjugate j.2.1) (y j.1)) + q (conjugate j.2.1) j.1
  have lc : IsLocallyConstant fun b : zeroAt (n := n) X.connᶜ => X.ι (φ (y + b.1)) := (hφ.comp X.ι).comp_continuous (continuous_subtype_val.const_add y)
  have A2 := Disc.Sym.level (Disc.Sym.fractionHypotheses_indicator zs W1 W2 (E (Φ * ∏ j, ξ j ^ e' j)).2) (K (∏ j, nu X j.2 ^ e' j) * ∏ j, u j ^ e' j).2 lc
    (fun _ => mem_of_indicator_ne_zero) fun v Ψ h1 h2 H => by
      rw [← hK v, ← Subring.coe_mul, ← AddSubgroupClass.coe_sub]
      refine k1 _ _ h1 h2 fun b hb => ?_
      obtain ⟨hb, rfl⟩ := H b hb
      have t1 := tay b rΦ (.C (φ (y + b.1))) (K (X.ι (φ (y + b.1))))
        (((J' hb).and ((hφ.eventually_eq _).comap X.co)).mono fun _ h => by simpa [h.2] using h.1.1) (by simp [hK])
      have t2 (j) : Ideal.Quotient.mk (van Y r b) (E (ξ j)) = Ideal.Quotient.mk _ (K (nu X j.2) * u j) := by
        obtain ⟨l, J, o⟩ := ((J' hb).and ((oξ j).translate_bar _)).exists
        obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' r2
        refine Ideal.Quotient.eq.2 ((o.quasi h (h0 b) (J.2.2.1 j)).congr_left fun x => ?_)
        have g := o.germ (h0 b)
        have ad := congrFun (h.add g (germ o.ch.tube (h0 b) (limit_const o.ch.tube (X.Ω j.2 / X.ι (2 * π * Complex.I) * bar X j (y + b.1))))) x
        rw [Pi.add_apply, h.const, Pi.add_def] at ad
        simp only [sub_add_cancel, ← sh] at ad
        rw [eq_sub_of_add_eq ad.symm]
        obtain ⟨s, hs, -⟩ := exists_ringHom_padicEmb_algebraMap X.ι (conjugate j.2.1)
        have : s (b.1 j.1) * s (idem X.conn) = s (b.1 j.1) := by
          rw [← map_mul]; refine congrArg s (Ad.ev_ext fun w => ?_)
          rw [map_mul, Ad.ev_idem]; split_ifs with m
          exacts [mul_one _, (mul_zero _).trans (b.2 j.1 w m).symm]
        simp [hK, u, q, pts, Y.q_smul, Y.q_v, X.type, bar, nu, hs, this]; ring
      simp only [map_sub, map_mul, map_prod, map_pow, t1, t2, mul_pow, Finset.prod_mul_distrib, sub_self]
  have sm {α} (fin : (𝔾.ProductDisc n).IsFin α) (c g) : (𝔾.ProductDisc n).mul (K c * g).1 α = c • (𝔾.ProductDisc n).mul g.1 α := by
    rw [Subring.coe_mul, fin.mul_mul (K c).2 g.2, hK, Disc.mul_const]
  have ok' := Disc.Sym.ok zs (lc.mul ok.smooth) ok.compact.mul_left (one_mem _)
  rw [Matrix.det_submatrix_equiv_self, Matrix.det_mul_row, ← map_prod, ← RingHom.map_det] at A1
  rw [← Disc.Sym.num ok (Subtype.prop _), ← A1, ← sy.isFin.mul_mul (Subtype.prop _) (Subtype.prop _), ← Subring.coe_mul, mul_left_comm,
    sm sy.isFin, ← Disc.Sym.num ok' (Subtype.prop _), sm ok'.isFin, Disc.Sym.num ok' (Subtype.prop _), ← map_mul] at A2
  simp only [sym, ← Subalgebra.coe_pow, ← e1, map_pow]
  rw [Algebra.smul_def s, map_mul, show E (algebraMap ℂ _ s) = K (X.ι s) from Subtype.ext ((e2 s).trans (hK _).symm), sm sy.isFin, smul_comm, A2]
  refine congrArg₂ (fun Ψ u => X.ι s • (∏ j, nu X j.2 ^ e' j) • (𝔾.ProductDisc n).frac _ _ Ψ u 1) (funext fun b => ?_) (funext fun x => by simp [u, hK, q])
  by_cases m : y + b.1 ∈ S <;> simp [W, m, φ0]

theorem per_eq (e : n → (k →+* ℂ) → ℕ) : (∏ j : n × X.Φ, lam X j.2 ^ (e j.1 j.2 + 1)) * ∏ j : n × X.Φ, ((e j.1 j.2).factorial : ℂ_[p]) =
    (-1) ^ dim k n * X.per e * X.ι (Fr.fac fun j : n × X.Φ => e j.1 j.2) * ∏ j : n × X.Φ, nu X j.2 ^ e j.1 (conjugate j.2.1) := by
  rw [← Fin.prod_const (dim k n), (X.ord n).prod_comp fun _ => (-1 : ℂ_[p])]
  simp only [CMTypeData.per, Fr.fac, map_prod, ← Finset.prod_mul_distrib, lam, nu]
  refine Finset.prod_congr rfl fun j _ => ?_
  have := b_ne X (conjugate j.2.1)
  have := X.Ω_ne_zero j.2
  have := (map_ne_zero X.ι).2 Complex.two_pi_I_ne_zero
  generalize X.ι (2 * π * Complex.I) = w at this
  rw [neg_pow]
  simp only [map_mul, map_pow, map_neg, map_one, map_natCast, mul_pow, div_pow]
  field_simp; ring

end ArtinSoluble.Z.K.ResidueDiscCover.PolarPartNumerator
