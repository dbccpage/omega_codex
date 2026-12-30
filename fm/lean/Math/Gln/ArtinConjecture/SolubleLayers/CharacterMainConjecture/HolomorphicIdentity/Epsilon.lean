import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.HolomorphicIdentity.IntegralUnits
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.HolomorphicIdentity.Epsilon.IntegralUnit
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.HolomorphicIdentity.Epsilon.Dominant
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.ZetaForm.DeterminantForms
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.CriticalTwists.Induced
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.CriticalTwists.DeepGammaFactors
noncomputable section
namespace ArtinSoluble.C.Mix.HolomorphicIdentity
open Filter Lines
open PadicHodge (Qp Γ epsL)
open scoped SpreadingBranches

variable {p : ℕ} [Fact p.Prime] {B : Z.Base p} {t : Typ B} {K L : LimitField p} {S T : Set (Place p)} {F : Z.Flip B} {τ : GQ}

namespace EpsilonRatio
variable {E : IntermediateField ℚ_[p] (PadicAlgCl p)} [FiniteDimensional ℚ_[p] E] {J J' k R : Type} [Fintype J] [Fintype J'] [Field k] [Field R]

theorem bij_lists {H Φ} (hE : E.fixingSubgroup = H) {s : J → Γ p} {s' : J' → Γ p} (l : Loc.Lists H Φ s') (mem : ∀ j, s j ∈ Φ)
    (inj : ∀ j l, (s j)⁻¹ * s l ∈ H → j = l) (e : Option J ⊕ Option J' ≃ Fin (H.index + 2)) :
    Function.Bijective (Sum.elim (Rec.emb E ∘ s) (Rec.emb E ∘ s')) ∧ Nonempty J := by
  have eq {a b} (h : Rec.emb E a = Rec.emb E b) : a⁻¹ * b ∈ H :=
    hE.le fun x => a.symm_apply_eq.2 ((algebraMap (Qp p) ℂ_[p]).injective (DFunLike.congr_fun h x).symm)
  have ne {a} (m : a ∈ Φ) (j) : Rec.emb E a ≠ Rec.emb E (s' j) := fun h => l.off j (by simpa using (l.stable a _ (eq h)).2 m)
  refine (and_iff_left_of_imp fun b => ?_).2 ((Fintype.bijective_iff_injective_and_card _).2
    ⟨.sumElim (fun _ _ h => inj _ _ (eq h)) (fun _ _ h => l.inj _ _ (eq h)) fun j => ne (mem j), ?_⟩)
  · obtain ⟨j | j, h⟩ := b.2 (Rec.emb E l.ne.some)
    exacts [⟨j⟩, (ne l.ne.some_mem j h.symm).elim]
  have := Fintype.card_congr e
  rw [Rec.card_emb, IntermediateField.finrank_eq_fixingSubgroup_index, hE]
  simp at this ⊢; omega

theorem exists_wtChar {a : E} (a0 : a ≠ 0) (s : J → Rec.Emb p E) (g : Rec.Emb p E → GQ) :
    ∃ u : AddChar (GQ → ℤ) (𝕌 p), ∀ k, u k = algebraMap ℂ_[p] _ ((-1) ^ (∑ j, k (g (s j))) * Rec.algChar (fun σ => k (g σ)) a)⁻¹ :=
  ⟨⟨fun k => algebraMap ℂ_[p] _ ((-1) ^ (∑ j, k (g (s j))) * Rec.algChar (fun σ => k (g σ)) a)⁻¹, by simp [Rec.algChar], fun k l => by
    rw [← map_mul, ← mul_inv, mul_mul_mul_comm, ← Rec.Ops.algChar_add a0, ← zpow_add₀ (by simp), ← Finset.sum_add_distrib]; rfl⟩, fun _ => rfl⟩

theorem loc_dec (fixed : IsFixedField K.toSubgroup) {fr : Frame t K} (χ : Z.Twist K) {i s} (m : s ∈ fr.H i) (h) :
    fr.loc χ i s = χ ⟨B.dec (toAbsoluteGalois p (fr.base i)) s, h⟩ := by
  obtain ⟨κ, hκ⟩ := exists_hom_eq_decAt (fr := fr) (i := i) rfl
  let a : K.toSubgroup := ⟨(ofAbsGaloisRat p (toAbsoluteGalois p (fr.base i)))⁻¹ * fr.base i, fixed _ (by simp)⟩
  refine (show fr.loc χ i s = χ (a * κ ⟨s, m⟩ * a⁻¹) by rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm, ← (hκ _).2]; rfl).trans (congrArg _ (Subtype.ext ?_))
  simpa [a, hκ, decAt, mul_assoc] using (B.dec_mul_left 1 (toAbsoluteGalois p (fr.base i)) s).symm

theorem det_scale [DecidableEq J] [DecidableEq J'] (e : J' ≃ J) (c : J → k) (M : J → J → k) :
    (Matrix.of fun a b => c a * M a b).det = (∏ a, c a) * (Matrix.of fun a b => M (e a) (e b)).det :=
  (Matrix.det_mul_column c (.of M)).trans (congrArg _ (Matrix.det_submatrix_equiv_self e _).symm)

theorem scale (f : k →+* R) {o ρ d g u δ d' : k} {x x' r : R} (h : f o * x = f ρ * (f d * r)) (e : x = x') (c) (a : g = c * o) (b : u * δ * d' = c * ρ * d) :
    f g * x' = f u * f δ * r * f d' := by
  replace b := congrArg f b
  simp only [a, ← e, map_mul] at b ⊢
  linear_combination f c * h - r * b
end EpsilonRatio

set_option maxHeartbeats 600000 in
open Classical in
theorem exists_epsilon {f : ℕ} [NeZero f] (ind : F.Induces τ) (ht : t = .flip F τ) (sp : CanSpread t K f) (𝒞 : Z.Coeffs B)
    (fixed : IsFixedField K.toSubgroup) (wide : Wide t K T) {fr : Frame t K} {i} (D : Pres T fr i) (z : P.Roots p)
    {J : Type} [Fintype J] (s : J → Γ p) (mem : ∀ j, s j ∈ fr.typ i) (inj : ∀ j l, (s j)⁻¹ * s l ∈ fr.H i → j = l)
    (e : Option J ⊕ Option {j // fr.base j = fr.base i} ≃ Fin ((fr.H i).index + 2)) :
    ∃ (u : AddChar (GQ → ℤ) (𝕌 p)) (μ : Polynomial (boundedHolomorphicSubalgebra₂ K T)), μ.Monic ∧
      ∀ T₁ χ k S χ', IsLevel K T₁ → T₁ ⊆ T → IsPt T₁ χ → t.Crit k → k τ + k (Qb.conj * τ) = 1 → IsAlgSeq B T₁ χ k S χ' →
      fr.BK .univ χ 0 → ∃ γ ≠ 0, ∃ δ, Root (atPt χ) μ δ ∧
        (∀ᶠ m in NatHyperfilter, ∀ I, Z.IsFinitePlaceSet (fixedGrp K) I → (∀ v ∈ I, v.char = p) → B.inducedPlace (toAbsoluteGalois p (fr.base i)) ∉ I →
          t.val (fixedGrp K) (S m) (I ∪ Z.primeOf (fixedGrp K) (B.inducedPlace (toAbsoluteGalois p (fr.base i)))) (χ' m) = γ * t.val (fixedGrp K) (S m) I (χ' m)) ∧
        ∀ (c : J → _) (Ω : J → _) (h : {j // fr.base j = fr.base i} → _) (w : Γ p → Qp p), (∀ j, IsExpAt z (fr.H i) (fr.loc χ i) (s j) (c j) (Ω j)) →
          (∀ j, h j ∈ P.Z1 (fr.H i) (P.ofChar (fr.loc χ i))) →
          algebraMap ℂ_[p] _ (γ * ∏ j, (k (toAbsoluteGalois p (B.dec 1 (s j) * fr.base i)) - 1).toNat.factorial / Ω j) *
            emb (Matrix.of fun a b => Sum.elim (Option.elim' (fun g => (fr.loc χ i g).1 - 1) c) (Option.elim' w h) a (D.x (e b))).det =
          u k * δ * (∑ a, ev T ℤ_[p] χ (D.r a) * emb (w (D.x a))) * algebraMap ℂ_[p] _ (Matrix.of fun a b : {j // fr.base j = fr.base i} =>
            (-k (toAbsoluteGalois p (B.dec 1 (fr.s a) * fr.base i))).toNat.factorial * expStar z (fr.loc χ i) (fr.s a) (h b)).det := by
  have L := (Loc.lists fr i sp.good sp.le).2
  obtain ⟨E, _, hE⟩ := P.Cris.exists_field L.isOpen
  have hK (s) : s ∈ E.fixingSubgroup ↔ B.loc (toAbsoluteGalois p (fr.base i)) s ∈ fixedGrp K := by
    rw [← show toAbsoluteGalois p (decAt B (fr.base i) s) = B.loc (toAbsoluteGalois p (fr.base i)) s from Zeta.Flip.Join.toGQ_decAt_eq_loc (Zeta.Flip.Join.ix fr i) s,
      Zeta.Flip.Join.mem_fixed fixed, hE, Loc.H_eq]; rfl
  obtain ⟨𝒢, _, _, _, ⟨A⟩⟩ := Rec.exists_ab E B.odd (Crit.DeepGammaFactors.exists_root fun s m => by rw [← B.eps_dec (toAbsoluteGalois p (fr.base i))]; exact sp.mu _ ((hK s).1 m))
  obtain ⟨U⟩ := Rec.LF.nonempty_unif p E
  obtain ⟨C, a, hC, a1, val⟩ := sp.good.val_gamma A hK z U
  have a0 : a ≠ 0 := by rintro rfl; simp at a1
  have C0 : C ≠ 0 := by rintro rfl; simp at hC
  obtain ⟨bij, ⟨j₀⟩⟩ := EpsilonRatio.bij_lists hE L mem inj e
  obtain ⟨m, ⟨x⟩⟩ := Finite.exists_equiv_fin J
  obtain ⟨m', ⟨y⟩⟩ := Finite.exists_equiv_fin {j // fr.base j = fr.base i}
  obtain ⟨μ, mon, H⟩ := EpsilonRatio.exists_roots hE A 𝒞 D sp wide z U (s := fun j => s (x.symm j)) (s' := fun j => fr.s (y.symm j)) (x j₀).pos (y ⟨i, rfl⟩).pos
    (by convert bij.comp (x.symm.sumCongr y.symm).bijective; funext j; cases j <;> rfl)
    ⟨L.1, L.2, L.3, fun _ => L.off _, fun _ _ h => y.symm.injective (L.inj _ _ h), fun t h => y.symm.surjective.exists.1 (L.surj t h)⟩
    ((x.symm.optionCongr.sumCongr y.symm.optionCongr).trans e) C0 (A.art (.mk0 a a0))
  choose g hg using Rec.emb_surjective E
  obtain ⟨u, hu⟩ := EpsilonRatio.exists_wtChar a0 (fun j => Rec.emb E (fr.s (y.symm j))) fun σ => toAbsoluteGalois p (B.dec 1 (g σ) * fr.base i)
  refine ⟨u, μ, mon, fun T₁ χ k S χ' hT sub pt cr one sq bk => ?_⟩
  obtain ⟨ψ, loc, H⟩ := H χ ⟨fun w n => pt.unr w (mt (@sub w) n), pt.pro⟩
    ⟨fun s => (bk.hyp i s).1 (base_mem_above.2 trivial), bk.ne_eps i, (bk.gen i).1 (base_mem_above.2 trivial)⟩
  have lim : ∀ᶠ m in NatHyperfilter, ∀ s : E.fixingSubgroup, ψ.toC (A.gal s) = χ' m (B.loc (toAbsoluteGalois p (fr.base i)) s) :=
    (Zeta.Flip.Join.ev_loc sq (toAbsoluteGalois p (fr.base i))).mono fun m h s => 
      (congrArg (fun u : (Qp p)ˣ => (u.1 : ℂ_[p])) ((loc s).symm.trans (EpsilonRatio.loc_dec fixed χ (hE.le s.2) _))).trans (h ⟨s, (hK s).1 s.2⟩).symm
  obtain ⟨n, e1, -, al⟩ := (lim.and sq.alg).exists
  obtain ⟨l, wl, hl, pure⟩ := al.hasWts A hK z U e1
  replace hl (s) : k (toAbsoluteGalois p (B.dec 1 s * fr.base i)) = l (Rec.emb E s) := by rw [hl, Zeta.Flip.Join.toAbsoluteGalois_dec_mul_base]; rfl
  rw [show k 1 + k Qb.conj = 1 by simpa [one] using AlgebraicSequences₂.wt_conj al 1 τ] at pure
  obtain ⟨sm, ne⟩ := pure one_ne_zero
  specialize ne (by decide)
  obtain ⟨ρ, root, H⟩ := H l wl (fun j => hl _ ▸ (cr _).2 (mem _)) sm (mul_ne_zero ne (Finset.prod_ne_zero_iff.2 (by simp [Nat.factorial_ne_zero])))
  refine ⟨C * Rec.smooth (ψ.on A.art) l a * _, mul_ne_zero (mul_ne_zero C0 (div_ne_zero ((map_ne_zero _).2 a0) (Rec.LF.algChar_ne l a0))) ne, _, root, ?_,
    fun c Ω h w ex coc => ?_⟩
  · filter_upwards [lim, sq.alg, Zeta.Flip.Join.ev_isLev fixed hT sq.level] with m e al lev I hI ch n
    exact val _ I _ k ψ l lev hI (fun v h => lev.above v (ch v h)) n al.1 al.2 cr e wl sm
  have eq := H (fun j => ex (x.symm j)) (fun j => coc (y.symm j)) w
  simp only [hu, hl, hg]
  refine EpsilonRatio.scale _ eq (congrArg emb (.trans (congrArg Matrix.det (by ext ((_ | _) | _ | _) <;> rfl))
    (Matrix.det_submatrix_equiv_self (x.symm.optionCongr.sumCongr y.symm.optionCongr) _)))
    (C * Rec.smooth (ψ.on A.art) l a * Rec.invGamma z U (Rec.smooth (ψ.on A.art) l) * ∏ j, ((l (Rec.emb E (s j)) - 1).toNat.factorial : ℂ_[p]))
    (by simp only [div_eq_mul_inv, Finset.prod_mul_distrib, mul_assoc, x.symm.prod_comp fun j => (Ω j)⁻¹]) ?_
  have f1 (j) : (-l (Rec.emb E (s j))).toNat = 0 := by have := (cr _).2 (mem j); rw [hl] at this; omega
  have f2 (j : {j // fr.base j = fr.base i}) : (l (Rec.emb E (fr.s j)) - 1).toNat = 0 := by have := mt (cr _).1 (L.off j); rw [hl] at this; omega
  have f0 : ∏ j : {j // fr.base j = fr.base i}, ((-l (Rec.emb E (fr.s j))).toNat.factorial : ℂ_[p]) ≠ 0 := Finset.prod_ne_zero_iff.2 (by simp [Nat.factorial_ne_zero])
  rw [EpsilonRatio.det_scale y.symm, Rec.gammaStar, ← bij.prod_comp, Fintype.prod_sum_type, Rec.smooth, Rec.Ops.on_unit _ _ a0]
  simp only [Sum.elim_inl, Sum.elim_inr, Function.comp, f1, f2, Nat.factorial_zero, Nat.cast_one, div_one, one_div, Finset.prod_inv_distrib]
  field_simp

end ArtinSoluble.C.Mix.HolomorphicIdentity
