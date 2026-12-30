import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.LocalComponents.PrincipalSeriesLine
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Parameters.OneField
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.FullPrincipalSeries
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.GaloisCentralCharacter
noncomputable section
namespace ArtinSoluble.L.Multivectors.LocalComponents
open Filter Topology Polynomial NumberField IsDedekindDomain
open Z.Form (InSeries)
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {N : ℕ}
attribute [local irreducible] PadicHodge.res

open Classical in
theorem same_chars {η η' : Fin N → Kˣ →* ℂ_[p]ˣ} (ram : ∀ i, ¬ Unram (η i) → ∀ j ≠ i, Unram (η j))
    (eu : ∏ i with Unram (η i), (1 - C (η i (Par.ϖ K) : ℂ_[p]) * X) = ∏ i with Unram (η' i), (1 - C (η' i (Par.ϖ K) : ℂ_[p]) * X))
    (pr : ∏ i, η i = ∏ i, η' i) : Finset.univ.val.map η = Finset.univ.val.map η' := by
  have key (η : Fin N → Kˣ →* ℂ_[p]ˣ) : (Finset.univ.val.map η).filter (fun χ : Kˣ →* ℂ_[p]ˣ => Unram χ) =
      (∏ i with Unram (η i), (1 - C (η i (Par.ϖ K) : ℂ_[p]) * X)).roots.map fun r => Par.unr K (Function.invFun Units.val r⁻¹) := by
    rw [roots_prod _ _ fun h => by simpa [eval_prod] using congrArg (eval 0) h, Multiset.map_bind, Multiset.filter_map, ← Multiset.bind_singleton]
    refine Multiset.bind_congr fun i h => ?_
    rw [← neg_sub, roots_neg, ← C_1, roots_C_mul_X_sub_C _ (Units.ne_zero _), Multiset.map_singleton, mul_one, inv_inv,
      Function.leftInverse_invFun Units.val_injective]
    exact congrArg _ (MonoidHom.ext (Par.eq_zpow (Multiset.mem_filter.1 h).2))
  have aux {G : Type} [CommGroup G] (P : G → Prop) (M M' : Multiset G) (e : M.filter P = M'.filter P) (c : M.card = M'.card)
      (pr : M.prod = M'.prod) (le : (M.filter (¬ P ·)).card ≤ 1) : M = M' := by
    rw [← M.filter_add_not P, ← M'.filter_add_not P, e] at c pr ⊢
    generalize M.filter (¬ P ·) = A, M'.filter (¬ P ·) = A' at *
    simp only [Multiset.card_add, Multiset.prod_add, add_right_inj, mul_right_inj] at c pr ⊢
    obtain h | h := Nat.le_one_iff_eq_zero_or_eq_one.1 le
    · rw [Multiset.card_eq_zero.1 h, Multiset.card_eq_zero.1 (c.symm.trans h)]
    · obtain ⟨a, rfl⟩ := Multiset.card_eq_one.1 h
      obtain ⟨b, rfl⟩ := Multiset.card_eq_one.1 (c.symm.trans h)
      simpa using pr
  refine aux (fun χ : Kˣ →* ℂ_[p]ˣ => Unram χ) _ _ (by rw [key, key, eu]) (by simp) pr ?_
  rw [Multiset.filter_map, Multiset.card_map]
  exact (Finset.card_le_one (s := {i | ¬ Unram (η i)})).2 fun i a j b => not_imp_comm.1 (ram j (Finset.mem_filter.1 b).2 i) (Finset.mem_filter.1 a).2

section
variable {F : Type} [NormedField F]

def nu (x : ℝ) : Fˣ →* ℂ := ⟨⟨fun u => (‖u.1‖ ^ x : ℝ), by simp⟩, by simp [Real.mul_rpow]⟩

theorem nu_apply (x) (u : Fˣ) : nu x u = (‖u.1‖ ^ x : ℝ) := rfl
theorem nu_ne (x) (u : Fˣ) : nu x u ≠ 0 := ((Group.isUnit u).map _).ne_zero

theorem inSeries [IsUltrametricDist F] {e : F →+* K} (c : Continuous e) {ι : ℂ →+* ℂ_[p]} (md : ∀ u : Fˣ, modul (e u) = ι ‖u.1‖)
    {η : Fin N → Kˣ →* ℂ_[p]ˣ} {χ : Fin N → Fˣ →* ℂˣ} {x} (hη : ∀ i u, η i (Units.map e.toMonoidHom u) = ι (nu x u * χ i u))
    {f : GL (Fin N) K → ℂ} (h : InPrincipalSeries η fun g => ι (f g)) : InSeries χ fun g => f (g.map e) / nu (x + (N - 1) / 2) g.det := by
  refine ⟨(periods fun g : GL (Fin N) F => f (g.map e) / nu (x + (N - 1) / 2) g.det).isOpen_of_mem_nhds (g := 1) ?_, fun b d t hd g => ?_⟩
  · obtain ⟨m, h⟩ := h.smooth
    have ce : Continuous (Matrix.GeneralLinearGroup.map (n := Fin N) e) := Continuous.units_map _ (continuous_id.matrix_map c)
    filter_upwards [ce.tendsto' 1 1 (map_one _) (hasBasis_cong.mem m),
      ((IsUltrametricDist.isOpen_sphere (0 : F) one_ne_zero).preimage (Units.continuous_val.matrix_det (n := Fin N))).mem_nhds (x := 1) (by simp)]
      with y a b g
    simp only [map_mul]
    exact congrArg₂ _ (ι.injective (congrFun (h _ a) (g.map e))) (by simp [nu_apply, mem_sphere_zero_iff_norm.1 b])
  have D : b.det = ∏ k, d k := Units.ext (by simp [Matrix.det_of_upperTriangular t, hd])
  have l : f (b.map e * g.map e) = (∏ k : Fin N, ‖(d k).1‖ ^ k.rev.1 * (nu x (d k) * χ k (d k))) * f (g.map e) :=
    ι.injective ((h.left (b.map e) (fun k => Units.map e.toMonoidHom (d k)) ⟨t.map e, fun k => congrArg e (hd k)⟩ _).trans (by
      simp only [borel, hη]; simp [md]))
  simp only [map_mul]
  rw [l, D, map_prod, mul_div_mul_comm, ← Finset.prod_div_distrib]
  refine congrArg (· * _) (Finset.prod_congr rfl fun k _ => ?_)
  have p0 := norm_pos_iff.2 (d k).ne_zero
  rw [← mul_assoc, mul_div_right_comm, nu_apply, nu_apply, ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_div, ← Real.rpow_natCast,
    ← Real.rpow_add p0, ← Real.rpow_sub p0, Complex.ofReal_cpow p0.le, Fin.val_rev, Nat.cast_sub k.2]
  congr 2; push_cast; ring

end
variable {B : Base p} {W : Basic} {π : Z.Form} (hπ : Fam.IsBasic B W π) {g : GQ} {w : RamanujanSelberg.Pl π.K} {e : w.adicCompletion π.K ≃+* K}
  (c : Continuous e) (h : ∀ x : π.K, (e (algebraMap π.K _ x) : PadicAlgCl p) = B.j (g x))
include c h

theorem eq_pl_inducedPlace : w = π.pl (B.toZ.inducedPlace g) := HeightOneSpectrum.ext <| w.isMaximal.eq_of_le (HeightOneSpectrum.isPrime _).ne_top fun x hx =>
  (B.toZ.ind_inducedPlace g _).2 <| by
    have t := (c.tendsto 0).comp (tendsto_pow_atTop_nhds_zero_of_norm_lt_one ((FinitePlace.norm_lt_one_iff_mem π.K w x).2 hx))
    simp only [Function.comp_def, map_pow, map_zero, tendsto_pow_atTop_nhds_zero_iff_norm_lt_one] at t
    exact (congrArg norm ((Op.CentralCharacterReciprocity.emb_eq B g _).trans (h x).symm)).trans_lt t

include hπ

theorem dict (u : (w.adicCompletion π.K)ˣ) : (modul (e u) = B.ι ‖u.1‖ ∧ ‖u.1‖ = ((LocalCorrespondence.lf w).q : ℝ) ^ (-Par.ord (Units.map e.toRingHom.toMonoidHom u))) ∧
    ∀ a, LocalCorrespondence.IsArt a → ∃ s, a (LocalCorrespondence.lf w) s = u ∧ ∀ ω V, Fam.IsCC B π ω → π.IsPar w V →
    ω (decompositionEmbedding₃ B g (art K (Units.map e.toRingHom.toMonoidHom u))) = B.ι (nu π.x u ^ π.f.n * (V.ρ s).det) := by
  obtain rfl := eq_pl_inducedPlace c h
  have E : ClassFieldsTheory.T.Emb (Z.PadicHeckeCharacter.pt π.K (B.toZ.inducedPlace g)) (B.toZ.emb g) (K.val.toRingHom.comp e.toRingHom) :=
    ⟨B.toZ.ind_inducedPlace g, continuous_subtype_val.comp c, fun x => (h x).trans (Op.CentralCharacterReciprocity.emb_eq B g _).symm⟩
  let Y : ClassFieldTheory₃.Model K (B.toZ.emb g) := ⟨_, _, E, Subgroup.ext fun s => (ClassFieldsTheory.LT.mem_decompositionSubgroup_iff_fixes E).trans (e.surjective.forall (p := fun x : K => s x = x)).symm⟩
  have q := Z.PartialLFunctionIdentity.residueCard_place_eq_char_pow_resDeg π (B.toZ.inducedPlace g)
  rw [B.toZ.char_inducedPlace] at q
  obtain ⟨f, dg⟩ := Par.model_deg Y q
  obtain ⟨t, t1, t2⟩ := Y.rel_artinMap (Units.map e.toRingHom.toMonoidHom u)
  obtain ⟨ω, cc, al⟩ := hπ.exists_cc
  obtain ⟨a, ha, ow⟩ := Z.Form.CentralCharacterDeterminant.on_weil (B := B.toZ) al cc.2
  obtain ⟨s, s1, s2, s3⟩ := ow (B.toZ.inducedPlace g) t
  have su : a _ s = u := s2.trans (Units.ext (e.injective (congrArg Units.val t2)))
  have nm : ‖u.1‖ = ((LocalCorrespondence.lf (π.pl (B.toZ.inducedPlace g))).q : ℝ) ^ LocalCorrespondence.LF.deg s := su ▸ (ha _).2.1 s
  refine ⟨⟨?_, by rw [nm, s1.trans (dg t), t2]⟩, fun a' ha' => ⟨s, Z.Form.FC.llc.2.2.2.1 a a' ha ha' ▸ su, fun ω' V cc' hV => ?_⟩⟩
  · rw [nm, s1.trans (dg t), t2, q, f]
    exact (congrArg (fun n => (p : ℂ_[p]) ^ (-n)) (Par.valuation_norm (Units.map e.toRingHom.toMonoidHom u))).trans (by simp [zpow_mul])
  · have : nu π.x u = LocalCorrespondence.LF.nrm π.x s := by
      rw [nu_apply, nm, ← Real.rpow_intCast_mul (Nat.cast_nonneg _), Complex.ofReal_cpow (Nat.cast_nonneg _)]; simp [LocalCorrespondence.LF.nrm]
    rw [this, ← s3 V hV, Fam.LimitFieldTwists.cc_unique cc cc' _ (Z.PadicHeckeCharacter.mem_grp t)]
    exact congrArg ω' ((t1.trans (congrFun (B.toZ.loc_eq_res g) _).symm).trans (Par.decompositionEmbedding_eq_loc _).symm).symm

theorem exists_series {η : Fin π.f.n → Kˣ →* ℂ_[p]ˣ} (par : IsPar B π g η) {n} (toral : ∀ v, Fam.ToralAt π v n) {σ} (l : RegularReciprocity.St.LocOf w π.f.φ σ) :
    (∀ i u, (η i u : ℂ_[p]) ∈ B.ι.fieldRange) ∧ ∃ ev : σ.V →ₗ[ℂ] ℂ, ∀ f : _ → ℂ, InPrincipalSeries η (fun g => B.ι (f g)) →
      ∃ y, ∀ b : GL (Fin π.f.n) (w.adicCompletion π.K), nu (π.x + (π.f.n - 1) / 2) b.det * ev (σ.π b y) = f (b.map e.toRingHom) := by
  classical
  obtain ⟨V, hV, N0, d⟩ : ∃ V, π.IsPar w V ∧ V.N = 0 ∧ ∀ u, (V.ρ u).IsDiag := by
    rw [eq_pl_inducedPlace c h]; exact (toral _).imp fun _ k => ⟨k.1, k.2.1, k.2.2.1⟩
  obtain ⟨a, _, _, ha, -⟩ := Z.Form.FC.llc.2.2.1
  obtain ⟨χ, cχ, d⟩ := Z.Form.exists_chars ha d
  have D := dict hπ c h
  obtain ⟨E, hE⟩ : ∃ E : (w.adicCompletion π.K)ˣ ≃* Kˣ, ∀ u, Units.map e.toRingHom.toMonoidHom u = E u := ⟨Units.mapEquiv e.toMulEquiv, fun _ => rfl⟩
  obtain ⟨η', hη⟩ : ∃ η' : Fin π.f.n → Kˣ →* ℂ_[p]ˣ, ∀ i u, η' i (E u) = B.ι (nu π.x u * χ i u) :=
    ⟨fun i => (B.ι.toMonoidHom.comp (nu π.x * (Units.coeHom ℂ).comp (χ i))).toHomUnits.comp E.symm.toMonoidHom, by simp⟩
  have nm u : ‖u.1‖ = ((LocalCorrespondence.lf w).q : ℝ) ^ (-Par.ord (E u)) := hE u ▸ (D u).1.2
  have q1 : (1 : ℝ) < (LocalCorrespondence.lf w).q := mod_cast Z.Form.FC.one_lt_q _
  have un i : Unram (η' i) ↔ ∀ u, ‖u.1‖ = 1 → χ i u = 1 := E.surjective.forall.trans <| forall_congr' fun u => imp_congr_ctx
    (by rw [nm, zpow_eq_one_iff_right₀ (Nat.cast_nonneg _) q1.ne', neg_eq_zero, Par.ord_eq_iff, zpow_zero]) fun k => by
      rw [← Units.val_eq_one, hη, map_eq_one_iff _ B.ι.injective, nu_apply, k]; simp
  have same := same_chars (η' := η') (fun i n => (par.ram i n).2) (by
    obtain ⟨ϖ, hϖ⟩ := E.surjective (Par.ϖ K)
    rw [← par.euler (Par.ϖ K) (Par.unif K).lt (Par.unif K).max, Z.Form.H, Par.place_eq, ← eq_pl_inducedPlace c h,
      hV.euler_chars N0 ha d (ϖ := ϖ) (by simp [nm, hϖ]), Polynomial.map_prod]
    exact Finset.prod_congr (Finset.filter_congr fun i _ => (un i).symm) fun i _ => by simp [← hϖ, hη, nu_apply]) (by
    obtain ⟨ω, cc, k⟩ := par.cen
    refine MonoidHom.ext (E.surjective.forall.2 fun u => Units.ext ?_)
    obtain ⟨s, rfl, hs⟩ := (D u).2 a ha
    have := hs ω V cc hV
    rw [hE] at this
    simpa [d, hη, Finset.prod_mul_distrib] using (k _).symm.trans this)
  choose j _ hj using fun i => Multiset.mem_map.1 (same ▸ Multiset.mem_map_of_mem η (Finset.mem_univ_val i))
  obtain ⟨T, -, eq, im⟩ := hV.full (χ := fun i => χ (j i)) N0 ha (fun _ => cχ _) (fun s => by
    refine mul_left_cancel₀ (nu_ne π.x (a _ s)) (B.ι.injective ?_)
    simp only [LocalCorrespondence.WD.tr, d, Matrix.trace_diagonal, Finset.mul_sum, map_sum, ← hη, hj]
    have := congrArg (fun M => (M.map fun χ : Kˣ →* ℂ_[p]ˣ => (χ (E (a _ s))).1).sum) same.symm
    simp only [Multiset.map_map] at this; exact this) l
  refine ⟨fun i => E.surjective.forall.2 fun u => ⟨_, hj i ▸ (hη _ u).symm⟩, .proj 1 ∘ₗ T, fun f hf => ?_⟩
  refine ((im _).1 (inSeries (e := e.toRingHom) (x := π.x) c (fun u => (D u).1.1) (fun i u => by rw [hE, ← hj, hη]) hf)).imp fun y hy b => ?_
  rw [LinearMap.comp_apply, LinearMap.proj_apply, eq, hy, one_mul]
  exact mul_div_cancel₀ _ (nu_ne _ _)

end ArtinSoluble.L.Multivectors.LocalComponents
