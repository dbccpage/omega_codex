import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.LocalDensity.OnePlace
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.LocalDensity.Torus
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.LocalDensity.Coefficients
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.BlochKatoComparison
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.Halves
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.DeterminantMap
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.ConeExponentials
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.VolumeFormExistence
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Reciprocity.Main
open Filter Topology IsLocalRing
noncomputable section
namespace ArtinSoluble.L.CharacterCase.DL
open C
open C.Mix (𝕌)
open PadicHodge (Qp)
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {𝒢 G Λ W : Type} [CommGroup 𝒢] [TopologicalSpace 𝒢] [IsFiniteZpModule p 𝒢]
  [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] (A : Rec.Ab K 𝒢) {a : ℕ} {s : Bool → Fin a → PadicAbsoluteGaloisGroup₂ p} (z : P.Roots p)

section
variable {F : Type} [NormedField F] [NormedAlgebra (PadicAlgCl p) F] [NormedAlgebra ℚ_[p] F] [IsUltrametricDist F] [CompleteSpace F]

theorem exp_val {Fr : Blk.Frame K} {κ} (sc : Scales Fr z κ) {χ : Rec.Char p 𝒢} {k} (w : Rec.HasIntegerWeights (χ.on A.art) k) {s : PadicAbsoluteGaloisGroup₂ p} (hk : 1 ≤ k (Rec.emb K s))
    {ψ : K.fixingSubgroup →ₜ* Fˣ} (hψ : ∀ g, (ψ g : F) = algebraMap (Qp p) F (χ (A.gal g))) {δ V} (v : IsVal (δ := δ) ψ V) :
    Blk.Pos δ (s.toAlgHom.comp K.val) ∧ ∃ (e : _) (y : commutator K.fixingSubgroup → Qp p) (Ω : ℂ_[p]) (r : F), Rec.IsExp K z (A.toGal χ) s (k (Rec.emb K s)) e ∧
      (∀ g, e g.1.1 = y g • Ω) ∧ (fun g => algebraMap _ F (y g)) = r • V (Fr.exp δ (s.toAlgHom.comp K.val)) := by
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (zero_le_one.trans hk)
  refine ⟨⟨n, by omega, by rw [wt_eq A w (fun u => by rw [v.eq]; exact hψ _), hn, Int.cast_natCast]⟩, ?_⟩
  obtain ⟨e, he⟩ := A.exists_isExp z w hk
  obtain ⟨ξ, hξ⟩ : ∃ ξ : K.fixingSubgroup →ₜ* ℂ_[p]ˣ, ∀ g, (ξ g : ℂ_[p]) = (χ (A.gal g) : Qp p) :=
    ⟨(Chars.map (algebraMap (Qp p) ℂ_[p]) (norm_algebraMap' _) χ).comp A.gal, fun _ => rfl⟩
  have gal (g : K.fixingSubgroup) : A.toGal χ g = χ (A.gal g) := dif_pos g.2
  obtain ⟨r, hr⟩ : ∃ r : ℂ_[p], cl (onUnits ξ) (fun g => e g.1) = r • Fr.exp _ (s.toAlgHom.comp K.val) :=
    let ⟨_, _, h⟩ := sc s; ⟨_, h (χ.comp A.gal) _ (onUnits ξ) _ e gal (fun w => by rw [Blk.onUnits_recip, hξ]; rfl) he⟩
  have eq (g) : Blk.cp p F (ξ g) = ψ g := by rw [hξ, hψ, Blk.cp_coe_eq_algebraMap]
  have sp : Blk.Spec (Blk.cp p F) (onUnits ξ) δ := ⟨Blk.isHom_scalarMap p F, fun u => by rw [v.eq]; exact eq _⟩
  have := v.map sp eq (z := fun g => e g.1) ⟨he.isCocycle.cont.restrict, fun g h => by rw [hξ, ← gal]; exact he.isCocycle.mul _ g.2 _ h.2⟩
  rw [hr, LinearMap.map_smulₛₗ, Fr.map_exp A.odd sp Blk.cp_coe_eq_algebraMap ⟨n, by omega, by rw [wt_eq A w (δ := onUnits ξ) (fun u => hξ _), hn, Int.cast_natCast]⟩, V.map_smul] at this
  obtain ⟨-, _, y, Ω, -, -, ⟨_, _, _, _, -, -, -, -, Ω0, -⟩, hy⟩ := id he
  refine ⟨e, (y ·.1.1), Ω⁻¹, Blk.cp p F Ω * Blk.cp p F r, he, fun g => by rw [hy _ g.1.2, Algebra.smul_def]; rfl, ?_⟩
  rw [mul_smul, this]; ext g
  rw [Pi.smul_apply, smul_eq_mul, ← map_mul, hy _ g.1.2, mul_div_cancel₀ _ Ω0, Blk.cp_coe_eq_algebraMap]

theorem main [IsAlgClosed F] [NormedAlgebra ℂ_[p] F] (tower : ∀ x : Qp p, algebraMap (Qp p) F x = algebraMap ℂ_[p] F x)
    [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ] [PComplete p Λ] {ι : Λ →+* F} (pt : IsPoint ι) (hι : Function.Injective ι)
    (u : Blk.Unr p →+* Λ) (hu : ∀ a, ι (u a) = algebraMap (Qp p) F a) (hs : IsList K s) (t : Bool) (j : 𝒢 →ₜ* G) (inj : ∀ g, j g = 1 → IsOfFinOrder g)
    {Z : Chars G F → (Fin a → commutator K.fixingSubgroup →₀ F) → F} (pol : Pol ι Z) (η : Rec.Char p G) {k} (hη : Rec.HasIntegerWeights (Rec.Char.on (η.comp j) A.art) k)
    (hk : ∀ i, 1 ≤ k (Rec.emb K (s t i)))
    (h : ∀ χ, IsOfFinOrder (χ / η) → ∀ (e : Fin a → PadicAbsoluteGaloisGroup₂ p → ℂ_[p]) (c : Fin a → commutator K.fixingSubgroup →₀ Qp p),
      (∀ i, Rec.IsExp K z (A.toGal (χ.comp j)) (s t i) (k (Rec.emb K (s t i))) (e i)) → (∀ i l, (c i).sum (fun g x => x • e l g.1.1) = 0) →
      Z (Chars.map (algebraMap (Qp p) F) (norm_algebraMap' F) χ) (fun i => (c i).mapRange (algebraMap (Qp p) F) (map_zero _)) = 0) (χ c) : Z χ c = 0 := by
  have := hs.quad
  obtain ⟨Fr, sc⟩ := exists_normal K A.odd z
  obtain ⟨D⟩ := Blk.nonempty_bd A.odd Fr
  obtain ⟨n, q, -, -, tor⟩ := IsFiniteZpModule.exists_torus (p := p) G
  have full := full A (q.comp j) fun g o => let ⟨m, m0, e⟩ := ((tor (j g)).2 o).exists_pow_eq_one; (inj _ ((map_pow j g m).trans e)).of_pow m0.ne'
  obtain ⟨l, hl⟩ := exists_log K
  obtain ⟨ℓ, hℓ⟩ := full l
  simp only [← hℓ] at hl
  obtain ⟨E, loc, eℓ, -⟩ := exists_edge (onUnits (j.comp A.gal)) (ℓ.comp q) hl
  obtain ⟨E', loc', rfl, top⟩ := exists_edge (onUnits (q.comp (j.comp A.gal))) ℓ hl
  have hom : E.IsHom E' q := ⟨fun _ _ => top ▸ trivial, fun _ _ => by rw [eℓ]; rfl⟩
  obtain ⟨Y⟩ := nonempty_halves A.odd D loc u pt hι fun a => (hu a).trans (tower _)
  obtain ⟨e, he⟩ : ∃ e : Fin a ≃ cmType K t, ∀ i, (e i).1 = (s t i).toAlgHom.comp K.val := by
    refine ⟨.ofBijective (fun i => ⟨_, Finset.mem_filter.2 ⟨Finset.mem_univ _, hs.side t i⟩⟩)
      ⟨fun i l e => congrArg Prod.snd (hs.bij.1 (a₁ := (t, i)) (a₂ := (t, l)) (congrArg Subtype.val e)), fun ⟨σ, m⟩ => ?_⟩, fun _ => rfl⟩
    obtain ⟨⟨t', i⟩, rfl⟩ := hs.bij.2 σ
    obtain rfl : t' = t := (hs.side t' i).symm.trans (Finset.mem_filter.1 m).2
    exact ⟨i, rfl⟩
  refine core A.odd D.toBd₀ loc' full pt _ q rfl (by rw [← Fintype.card_of_bijective hs.bij]; simp) e pol χ c fun b =>
    (hom.tendsto F |> (E.tendsto_mul χ).comp).eventually (spread pt A.odd loc Y hu e pol (Chars.map (algebraMap (Qp p) F) (norm_algebraMap' F) η) ?_ c b)
  intro χ fin δ V v
  obtain ⟨ξ, o, eq⟩ := Chars.exists_map_eq_of_finOrder (algebraMap (Qp p) F) (norm_algebraMap' F) fin
  obtain rfl := (map_mul _ ξ η).trans (eq_div_iff_mul_eq'.1 eq)
  have w : Rec.HasIntegerWeights (Rec.Char.on ((ξ * η).comp j) A.art) k := by
    obtain ⟨U, hU⟩ := Chars.exists_level o
    rw [Rec.ClassFieldTheory₂.hasWts_iff] at hη ⊢
    filter_upwards [hη, (map_continuous (j.comp A.art)).tendsto' 1 1 (map_one _) U.mem_nhds_one] with x a b
    exact (congrArg₂ (· * ·) (hU _ b) a).trans (one_mul _)
  choose pos x y Ω r ex hx hy using fun i => exp_val A z sc w (hk i) (by exact fun _ => rfl) v
  simp only [he]
  refine ⟨pos, fun c kill => descend c _ (fun c d => ?_) y (fun c kill => h (ξ * η) (by rwa [mul_div_cancel_right]) x c ex fun i l => ?_)
    fun i l => by rw [hy, val_eq_valLinearMap, map_smul, ← val_eq_valLinearMap, kill, smul_zero]⟩
  · let S := (Pi.algHom F _ fun t : F => Polynomial.aeval (R := F) t).range
    refine Exists.imp (fun P e t => congrFun e t) (pol F S (fun _ => Chars.map _ (norm_algebraMap' F) (ξ * η)) (fun t => c + t • d) (fun _ => S.algebraMap_mem _) fun i u m => ?_)
    convert S.add_mem (over_const c S i u m) (S.mul_mem ⟨.X, rfl⟩ (over_const d S i u m)) using 1
    ext; simp [Gal.val]
  simp only [hx, smul_smul, Finsupp.sum, ← Finset.sum_smul]
  exact smul_eq_zero_of_left (kill i l) _

theorem pol_eval [CommRing Λ] [IsLocalRing Λ] {ι : Λ →+* F} (pt : IsPoint ι) {σ Γ : Type} (Φ : MvPolynomial (Fin a × σ) (Iwasawa Λ G)) (h : σ → Γ → Iwasawa Λ G) :
    Pol ι fun (χ : Chars G F) (c : Fin a → Γ →₀ F) => Φ.eval₂ (pt.evHom (p := p) χ) fun x => Gal.val (c x.1) fun g => pt.evHom χ (h x.2 g) := fun X S χ c m o => by
  induction Φ using MvPolynomial.induction_on with
  | C x => simp only [MvPolynomial.eval₂_C]; exact m x
  | add _ _ a b => simp only [MvPolynomial.eval₂_add]; exact S.add_mem a b
  | mul_X _ x a => simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]; exact S.mul_mem a (o _ _ fun _ => m _)
end

variable [CommRing W] [IsDomain W] [Algebra ℤ_[p] W] [Algebra W (𝕌 p)] [CA.IsCNL W] [PComplete p W] [co : Mix.Coef p W]

variable (p W) in
theorem exists_unr : ∃ (R : Edge.Pointed p (𝕌 p)) (w : W →+* R.S) (u : Blk.Unr p →+* R.S), Function.Injective R.ι ∧
    (∀ a, R.ι (w a) = algebraMap W _ a) ∧ ∀ a, R.ι (u a) = Mix.emb a.1 := by
  have := co.dvr
  have np := PComplete.mem_maximalIdeal p W
  obtain ⟨R, π, dv, w, d⟩ := exists_dvr_containing_frobenius_fixed (p := p) co.le co.lt np
  have := dv.isDiscreteValuationRing₂
  have := dv.complete
  have : PComplete p R := .of_mem (maximalIdeal R) (dv.nonunit (by simpa using co.lt _ np))
  refine ⟨⟨R, R.subtype, dv.point⟩, (algebraMap W _).codRestrict R w, Mix.emb.restrict (Blk.Unr p) R fun x m => ?_, Subtype.val_injective, fun _ => rfl, fun _ => rfl⟩
  refine Algebra.adjoin_induction (R := ℤ_[p]) (fun x ⟨n, n0, e⟩ => d _ n n0 (by rw [← map_pow, e])) (fun a => ?_)
    (fun _ _ _ _ a b => by rw [map_add]; exact add_mem a b) (fun _ _ _ _ a b => by rw [map_mul]; exact mul_mem a b) m
  have := w (algebraMap _ W a)
  rwa [co.zp] at this

theorem exists_pol (R : Edge.Pointed p (𝕌 p)) {w : W →+* R.S} (hw : ∀ a, R.ι (w a) = algebraMap W _ a) (j : 𝒢 →ₜ* G) {σ Γ : Type}
    (h : σ → Γ → Iwasawa ℤ_[p] 𝒢) (Φ : MvPolynomial (Fin a × σ) (Iwasawa W G)) : ∃ Z, Pol R.ι Z ∧ ∀ (χ : Rec.Char p G) (c : Fin a → Γ →₀ Qp p),
    (∀ f : Iwasawa W G →ₐ[W] 𝕌 p, (∀ g, f (Iwasawa.of W g) = Mix.emb (χ g : Qp p)) →
      Φ.eval₂ f.toRingHom (fun x => Mix.emb (Gal.val (c x.1) fun g => at₀ (χ.comp j) (h x.2 g))) = 0) ↔
    Z (Chars.map Mix.emb Mix.PointsOnArcs.norm_emb χ) (fun i => (c i).mapRange Mix.emb (map_zero _)) = 0 := by
  let _ : NormedAlgebra ℚ_[p] (𝕌 p) := .restrictScalars ℚ_[p] ℂ_[p] _
  let _ : NormedAlgebra (Qp p) (𝕌 p) := .restrictScalars (Qp p) ℂ_[p] _
  refine ⟨_, pol_eval (p := p) R.pt (Φ.map (Iwasawa.mapCoeff G w)) fun l g => Iwasawa.push _ j (Iwasawa.mapCoeff 𝒢 (w.comp (algebraMap _ W)) (h l g)), fun χ c => ?_⟩
  have hψ := Chars.map_apply Mix.emb Mix.PointsOnArcs.norm_emb χ
  generalize Chars.map Mix.emb Mix.PointsOnArcs.norm_emb χ = ψ at *
  obtain ⟨f, hf, -, uniq⟩ := Mix.PointsOnArcs.exists_pt W χ (Chars.norm_sub_one_lt χ)
  have e : (R.pt.evHom ψ).comp (Iwasawa.mapCoeff G w) = f.toRingHom :=
    congrArg AlgHom.toRingHom (uniq ⟨_, fun a => by simp [ev_algebraMap (p := p), hw]⟩ fun g => by simp [ev_of (p := p), hψ])
  have zp (a : ℤ_[p]) : R.ι (w (algebraMap _ W a)) = Mix.emb (algebraMap _ (Qp p) a) := (hw _).trans (co.zp a)
  have nm (a : ℤ_[p]) : ‖R.ι (w (algebraMap _ W a))‖ = ‖a‖ := by rw [zp, Mix.PointsOnArcs.norm_emb]; exact norm_algebraMap' (Qp p) (a : ℚ_[p])
  have pt : IsPoint (R.ι.comp (w.comp (algebraMap ℤ_[p] W))) := isPoint_of_norm (fun a => (nm a).trans_le a.2) fun a m => (nm a).trans_lt (PadicInt.not_isUnit_iff.1 m)
  have k (x) : R.pt.evHom ψ (Iwasawa.push _ j (Iwasawa.mapCoeff 𝒢 (w.comp (algebraMap _ W)) x)) = Mix.emb (at₀ (χ.comp j) x) := by
    rw [R.pt.evHom_apply, R.pt.ev_push, ev_mapCoeff]
    exact DFunLike.congr_fun ((pt.isPoint_evHom (ψ.comp j)).ext (DetMap.isPoint_alg (at₀ (χ.comp j))) (by simp [ev_algebraMap (p := p), zp]) (by simp [ev_of (p := p), hψ])) x
  have m (c : Γ →₀ Qp p) (y : Γ → Qp p) : Gal.val (c.mapRange Mix.emb (map_zero _)) (fun g => Mix.emb (y g)) = Mix.emb (Gal.val c y) := by
    simp [Gal.val, Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index, map_finsuppSum]
  simp only [MvPolynomial.eval₂_map, e, k, m]
  exact ⟨fun h => h f hf, fun h f' e => uniq f' e ▸ h⟩

end ArtinSoluble.L.CharacterCase.DL
