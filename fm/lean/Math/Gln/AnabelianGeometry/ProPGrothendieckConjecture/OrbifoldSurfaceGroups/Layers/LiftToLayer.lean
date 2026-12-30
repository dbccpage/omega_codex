import Gln.AnabelianGeometry.ProPGrothendieckConjecture.OrbifoldSurfaceGroups.Layers.ExponentCharacter

noncomputable section
namespace ProPGrothendieck.OrbifoldSurfaceGroup
open Multiplicative ProPGrothendieck.CuspidalExtension
open ProPGrothendieck.MeasureValuedCocycles (Pf ArithmeticCharacterCondition map_apply_ofAdd_eq_conj_of_one)
theorem exists_continuousHom_lift_of_injective {P Q E : Type} [Group P] [TopologicalSpace P] [Pf P] [Group Q] [TopologicalSpace Q] [Group E] [TopologicalSpace E] [Pf E]
    (j : P →ₜ* E) (hj : Function.Injective j) (h : Q →ₜ* E) (H : ∀ x, ∃ y, j y = h x) : ∃ κ : Q →ₜ* P, ∀ x, j (κ x) = h x := by
  choose κ hκ using H
  refine ⟨⟨MonoidHom.mk' κ fun a b => hj (by simp [hκ]), ?_⟩, hκ⟩
  exact (j.continuous.isClosedEmbedding hj).isInducing.continuous_iff.2 (h.continuous.congr fun x => (hκ x).symm)
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {B D E : Type} [Group B] [TopologicalSpace B] [Group D] [TopologicalSpace D] [Pf D] [Group E] [TopologicalSpace E] [Pf E]
  {χ : B →* ℤ_[p]ˣ} {j : D →ₜ* E} {π : E →ₜ* B} {m : Fin n → Multiplicative ℤ_[p] →ₜ* D} {a : Fin n → ℤ_[p]} {L : Lo p n} {f : L.E →ₜ* E} {O : Subgroup D} [Pf O]
theorem layer_cusp_conj_of_mem_openSubgroup (hS : ProPSurfaceSubgroupLemma) (hT : OrbifoldQuotientLemma2) (hL : LocalCurveCoverLemma) (ji : Function.Injective j) (hN : NotVirtuallyCommutative D) (ha : ∀ i t, m i (ofAdd t) = 1 ↔ a i ∣ t) (hO : MapsCuspsToMarks χ j π m a L.N f)
    (hn : 0 < n) (oo : IsOpen (O : Set D)) (tf : IsTorsionFreeSubgroup O) (no : (O.map j.toMonoidHom).Normal) :
    ∃ (k : ℕ) (L' : Lo p k) (ι : L'.E →ₜ* L.E) (φ : L'.P →ₜ* O) (a' : Fin k → ℤ_[p]), Function.Surjective ι ∧ IsCuspPowerQuotient L'.N.S φ a' ∧
      (∀ x, χ (π (f (ι x))) = L'.χ (L'.N.π x)) ∧ (∀ x, f (ι (L'.N.j x)) = j (φ x)) ∧ (∀ b, a' b ≠ 0 → φ (L'.N.S.c b (ofAdd 1)) = 1) ∧
      (∀ b, a' b = 0 → ∃ i q t, a i = 0 ∧ (φ (L'.N.S.c b (ofAdd 1)) : D) = q * m i t * q⁻¹) ∧
      ∀ i q t, a i = 0 → q * m i t * q⁻¹ ∈ O → ∃ (b : Fin k) (v : O) (r : ℤ_[p]), a' b = 0 ∧ q * m i t * q⁻¹ = (v * φ (L'.N.S.c b (ofAdd r)) * v⁻¹ : O) := by
  obtain ⟨φ, hφ, fj, -, hχ, hm⟩ := hO
  have hyp := (hT p _ n _ D _ φ a hφ hN hn).1
  let V := O.comap φ.toMonoidHom
  have mV (x) : x ∈ V ↔ φ x ∈ O := Iff.rfl
  have Vo : IsOpen (V : Set L.P) := oo.preimage φ.continuous
  obtain ⟨⟨k, i, q, e, hC⟩, H⟩ := hS p _ n _ L.N.S V hyp hn Vo
  have Vn : (V.map L.N.j.toMonoidHom).Normal := ⟨by
    rintro _ ⟨x, hx, rfl⟩ g
    obtain ⟨y, hy⟩ := Mx_exists_j_eq_conj L.N g x
    refine ⟨y, ?_, hy⟩
    obtain ⟨z, hz, h⟩ := no.conj_mem _ ⟨_, hx, rfl⟩ (f g)
    have : j z = j (φ y) := by rw [← fj, hy, map_mul, map_mul, map_inv, fj]; exact h
    exact (mV y).2 (ji this ▸ hz)⟩
  obtain ⟨L', ι, ιi, ιr, ιj, ιχ, ιc⟩ := hL p n k L ⊤ V i q e hyp hn isOpen_univ Vo le_top (Subgroup.normalizer_eq_top _).ge hC
  obtain ⟨κ, hκ⟩ := exists_continuousHom_lift_of_injective L.N.j L.N.inj (ι.comp L'.N.j) fun x => by
    obtain ⟨y, -, h⟩ := ιj.le ⟨x, rfl⟩; exact ⟨y, h⟩
  replace hκ (x) : L.N.j (κ x) = ι (L'.N.j x) := hκ x
  have κi : Function.Injective κ := fun x y h => L'.N.inj (ιi (by rw [← hκ, ← hκ, h]))
  have κ1 (x) : κ x ∈ V := by
    obtain ⟨y, hy, h⟩ := ιj.le ⟨x, rfl⟩
    exact L.N.inj (h.trans (hκ x).symm) ▸ hy
  have κ2 (y) (hy : y ∈ V) : ∃ x, κ x = y := by
    obtain ⟨x, h⟩ := ιj.ge ⟨y, hy, rfl⟩
    exact ⟨x, L.N.inj ((hκ x).trans h)⟩
  let ψ : L'.P →ₜ* O := ⟨(φ.comp κ).toMonoidHom.codRestrict O κ1, (φ.comp κ).continuous.subtype_mk _⟩
  have hψ (x) : (ψ x : D) = φ (κ x) := rfl
  choose v hv ιc using ιc
  have kc (b t) : κ (L'.N.S.c b (ofAdd t)) = v b * q b * L.N.S.c (i b) (ofAdd (p ^ e b * t)) * (v b * q b)⁻¹ :=
    map_apply_ofAdd_eq_conj_of_one _ _ κ.toMonoidHom κ.continuous _ _ (L.N.inj (((hκ _).trans (ιc b)).trans (congrArg _ (by group)))) t
  choose u hm using hm
  choose y hy using fun c => isConj_iff.1 (hm c)
  have φc (c t) : φ (L.N.S.c c (ofAdd t)) = y c * m c (ofAdd (u c * t)) * (y c)⁻¹ := map_apply_ofAdd_eq_conj_of_one _ _ φ.toMonoidHom φ.continuous _ _ (hy c).symm t
  have φ1 (c t) (h : a c ∣ t) : φ (L.N.S.c c (ofAdd t)) = 1 := by rw [φc, (ha _ _).2 (h.mul_left _)]; simp
  have dv (b) : (p : ℤ_[p]) ^ e b ∣ a (i b) := (hC.1 b _).1 (by rw [mV, map_mul, map_mul, φ1 _ _ dvd_rfl]; simp)
  have ψ1 (b t) (h : a (i b) ∣ p ^ e b * t) : ψ (L'.N.S.c b (ofAdd t)) = 1 := Subtype.ext (by rw [hψ, kc, map_mul, map_mul φ (_ * _), φ1 _ _ h]; simp)
  have H' := (H k i q e hC).2 a dv
  choose a' dv using dv
  have a0 (b) : a' b = 0 ↔ a (i b) = 0 := by
    rw [dv, mul_eq_zero_iff_left (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))]
  refine ⟨k, L', ι, ψ, a', MonoidHom.range_eq_top.1 ιr, ⟨fun o => ?_, subset_antisymm (fun x hx => ?_) ?_⟩, fun x => (hχ _).trans (ιχ x),
    fun x => by rw [← hκ, fj, hψ], fun b hb => ?_, fun b hb => ⟨i b, φ (v b * q b) * y (i b), _, (a0 b).1 hb, by
      rw [hψ, kc, map_mul, map_mul φ (_ * _), φc, map_inv, mul_inv_rev (φ _)]; simp only [mul_assoc]; rfl⟩, fun c d t h0 hd => ?_⟩
  · obtain ⟨x, hx⟩ := hφ.1 o
    obtain ⟨x, rfl⟩ := κ2 x ((mV x).2 (hx ▸ o.2))
    exact ⟨x, Subtype.ext hx⟩
  · have h1 : κ x ∈ (φ.toMonoidHom.ker : Set L.P) := congrArg Subtype.val hx
    rw [hφ.2] at h1
    set K := Subgroup.normalClosure (Set.range fun b => L'.N.S.c b (ofAdd (a' b)))
    have nK : ((K.map κ.toMonoidHom).comap V.subtype).Normal := ⟨by
      rintro z ⟨w, hw, h⟩ g
      obtain ⟨g', hg⟩ := κ2 g g.2
      refine ⟨_, Subgroup.Normal.conj_mem inferInstance w hw g', ?_⟩
      change κ w = z at h
      change κ _ = g * z * g⁻¹
      rw [map_mul, map_mul, map_inv, h, hg]; rfl⟩
    have h2 := closure_mono (t := κ '' K) (fun z hz => by
      obtain ⟨w, hw, rfl⟩ := H' z hz
      refine Subgroup.normalClosure_le_normal (N := (K.map κ.toMonoidHom).comap V.subtype) ?_ hw
      rintro w ⟨b, hb⟩
      obtain ⟨g, hg⟩ := κ2 _ (hv b)
      refine ⟨_, Subgroup.Normal.conj_mem inferInstance _ (Subgroup.subset_normalClosure (Set.mem_range_self b)) g⁻¹, ?_⟩
      change κ _ = w
      rw [map_mul, map_mul, inv_inv, map_inv, hg, kc, hb, ← dv]; group) h1
    obtain ⟨z, hz, h⟩ := ((κ.continuous.isClosedEmbedding κi).closure_image_eq _).le h2
    exact κi h ▸ hz
  · exact closure_minimal (Subgroup.normalClosure_le_normal (by rintro _ ⟨b, rfl⟩; exact ψ1 b _ (dv b).dvd)) (isClosed_singleton.preimage ψ.continuous)
  · refine Subtype.ext (tf _ (Subtype.prop _) (isOfFinOrder_iff_pow_eq_one.2 ⟨p ^ (a' b).valuation, pow_pos (Fact.out : p.Prime).pos _, ?_⟩))
    rw [← Subgroup.coe_pow, ← map_pow, ← map_pow, ← ofAdd_nsmul, ψ1]; · rfl
    rw [dv, nsmul_one, Nat.cast_pow]
    refine mul_dvd_mul_left _ ?_
    conv_lhs => rw [PadicInt.unitCoeff_spec hb]
    exact Units.mul_left_dvd.2 dvd_rfl
  · obtain ⟨x, hx⟩ := hφ.1 (d * (y c)⁻¹)
    obtain ⟨b, ⟨rfl, w, hw, r, rfl⟩, -⟩ := hC.2 c x
    have e1 : d * m (i b) t * d⁻¹ = φ (w * (q b * L.N.S.c (i b) (ofAdd ((u (i b))⁻¹ * toAdd t)) * (q b)⁻¹) * w⁻¹) := by
      have : ∀ s, w * (q b * L.N.S.c (i b) s * (q b)⁻¹) * w⁻¹ = w * q b * L.N.S.c (i b) r * L.N.S.c (i b) s * (w * q b * L.N.S.c (i b) r)⁻¹ := fun s => by
        rw [mul_assoc (w * q b), ← map_mul, mul_comm r, map_mul]; group
      rw [this, map_mul, map_mul φ (_ * _ * _), map_inv, hx, φc, Units.mul_inv_cancel_left, ofAdd_toAdd]; group
    rw [e1, ← mV, V.mul_mem_cancel_right (inv_mem hw), V.mul_mem_cancel_left hw, hC.1] at hd
    obtain ⟨t', ht⟩ := hd
    refine ⟨b, ⟨φ (w * (v b)⁻¹), mul_mem hw (inv_mem (hv b))⟩, t', (a0 b).2 h0, ?_⟩
    rw [e1, ht]
    change _ = φ _ * φ (κ _) * (φ _)⁻¹
    rw [kc, ← map_inv, ← map_mul, ← map_mul]
    congr 1; group
end ProPGrothendieck.OrbifoldSurfaceGroup
