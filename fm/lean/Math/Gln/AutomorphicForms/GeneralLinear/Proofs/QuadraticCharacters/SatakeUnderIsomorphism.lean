import Gln.AutomorphicForms.GeneralLinear.Proofs.QuadraticCharacters.InverseFieldMaps

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.QuadraticConjugateForms
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.Proofs₂.AsaiPeriod

section
variable {k k' : Type} [Field k] [NumberField k] [Field k'] [NumberField k'] {n : ℕ}

theorem hecke_iso (hb : AdeleComponentProperties k) (hb' : AdeleComponentProperties k') (hc : AdelicGLComponentProperties k n) (hc' : AdelicGLComponentProperties k' n)
    {v : Pl k} {w : Pl k'} (L : v.adicCompletion k →+* w.adicCompletion k') (L' : w.adicCompletion k' →+* v.adicCompletion k)
    (hL : ∀ x, Valued.v (L x) = Valued.v x) (hLL : ∀ y, L (L' y) = y) {i : ℕ} {ϖ : (v.adicCompletion k)ˣ} (hϖ : Unif v ϖ)
    (f : GL (Fin n) (w.adicCompletion k') → ℂ) (hf : ∀ x ∈ KO w n, ∀ h, f (h * x) = f h) :
    Unif w (Units.map L.toMonoidHom ϖ) ∧
    ∑ᶠ y ∈ MulAction.orbit (KO v n) ((blockScalarDiagonal i ϖ : GL (Fin n) (v.adicCompletion k)) : _ ⧸ KO v n),
        f (GeneralLinearGroup.map L y.out) =
      ∑ᶠ h ∈ MulAction.orbit (KO w n)
        ((blockScalarDiagonal i (Units.map L.toMonoidHom ϖ) : GL (Fin n) (w.adicCompletion k')) : _ ⧸ KO w n), f h.out := by
  set ϖ' := Units.map L.toMonoidHom ϖ with hϖ'def
  have hϖ' : Unif w ϖ' := by
    unfold Unif at hϖ ⊢
    show Valued.v (L ϖ.val) = _
    rw [hL, hϖ]
  refine ⟨hϖ', ?_⟩
  set Lg : GL (Fin n) (v.adicCompletion k) →* GL (Fin n) (w.adicCompletion k') := GeneralLinearGroup.map L with hLg
  have hko : ∀ y, Lg y ∈ KO w n ↔ y ∈ KO v n := map_mem_integralGL_iff hb hb' hc hc' L hL
  let Φ : GL (Fin n) (v.adicCompletion k) ⧸ KO v n → GL (Fin n) (w.adicCompletion k') ⧸ KO w n :=
    fun c => QuotientGroup.mk (Lg c.out)
  have hΦmk : ∀ y, Φ (QuotientGroup.mk y) = QuotientGroup.mk (Lg y) := by
    intro y
    obtain ⟨κ, hκ⟩ := QuotientGroup.mk_out_eq_mul (KO v n) y
    show QuotientGroup.mk (Lg (QuotientGroup.mk y : _ ⧸ KO v n).out) = _
    rw [hκ, map_mul]
    apply QuotientGroup.eq.2
    rw [_root_.mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one, ← map_inv]
    exact (hko _).2 (inv_mem κ.2)
  have hinj : Function.Injective Φ := by
    intro c1 c2 h
    have := QuotientGroup.eq.1 h
    rw [← map_inv, ← map_mul, hko] at this
    rw [← QuotientGroup.out_eq' c1, ← QuotientGroup.out_eq' c2]
    exact QuotientGroup.eq.2 this
  set Ov := MulAction.orbit (KO v n) ((blockScalarDiagonal i ϖ : GL (Fin n) (v.adicCompletion k)) : _ ⧸ KO v n) with hOv
  set Ow := MulAction.orbit (KO w n) ((blockScalarDiagonal i ϖ' : GL (Fin n) (w.adicCompletion k')) : _ ⧸ KO w n) with hOw
  have hstep : ∀ κ : KO v n, Φ (κ • (QuotientGroup.mk (blockScalarDiagonal i ϖ) : _ ⧸ KO v n)) =
      QuotientGroup.mk (Lg κ.1 * (blockScalarDiagonal i ϖ' : GL (Fin n) (w.adicCompletion k'))) := by
    intro κ
    have e : κ • (QuotientGroup.mk (blockScalarDiagonal i ϖ) : _ ⧸ KO v n) =
      QuotientGroup.mk (κ.1 * (blockScalarDiagonal i ϖ : GL (Fin n) (v.adicCompletion k))) := rfl
    rw [e, hΦmk, map_mul, hLg, map_blockScalar₂]
  have himg : Φ '' Ov = Ow := by
    apply Set.Subset.antisymm
    · rintro _ ⟨c, hc, rfl⟩
      obtain ⟨κ, rfl⟩ := hc
      change Φ (κ • (QuotientGroup.mk (blockScalarDiagonal i ϖ) : _ ⧸ KO v n)) ∈ Ow
      rw [hstep]
      exact ⟨⟨Lg κ, (hko _).2 κ.2⟩, rfl⟩
    · rintro _ ⟨κ, rfl⟩
      have e0 : Lg (GeneralLinearGroup.map L' κ.1) = κ.1 := by
        exact Units.ext (Matrix.ext fun a b => hLL _)
      have hm : GeneralLinearGroup.map L' κ.1 ∈ KO v n := (hko _).1 (by rw [e0]; exact κ.2)
      refine ⟨(⟨_, hm⟩ : KO v n) • (QuotientGroup.mk (blockScalarDiagonal i ϖ) : _ ⧸ KO v n), ⟨⟨_, hm⟩, rfl⟩, ?_⟩
      rw [hstep]
      show QuotientGroup.mk (Lg (GeneralLinearGroup.map L' κ.1) * _) = _
      rw [e0]; rfl
  rw [← himg, finsum_mem_image hinj.injOn]
  refine finsum_mem_congr rfl fun c _ => ?_
  obtain ⟨κ, hκ⟩ := QuotientGroup.mk_out_eq_mul (KO w n) (Lg c.out)
  show f (Lg c.out) = f (QuotientGroup.mk (Lg c.out) : _ ⧸ KO w n).out
  rw [hκ, hf _ κ.2]
end

section
variable {k k' : Type} [Field k] [NumberField k] [Field k'] [NumberField k'] [Algebra k k'] {n : ℕ}

theorem inclusion_finitePlace_embedding (hM : St_mat) (hc : AdelicGLComponentProperties k' n) (hck : AdelicGLComponentProperties k n) (X : Ext k k') (hE : ExtensionEmbeddingProperties X (le_refl n))
    {v : Pl k} {w : Pl k'} (hw : w.under (𝓞 k) = v) (hsp : ∀ x : Pl k', x.under (𝓞 k) = v → x = w)
    (y : GL (Fin n) (v.adicCompletion k)) :
    X.j le_rfl (finitePlaceEmbedding v y) = finitePlaceEmbedding w (GeneralLinearGroup.map (X.loc w v hw) y) := by
  apply hc.ext
  · rw [hE.inf, (hck.jF v y).1, map_one, map_one, (hc.jF w _).1]
  · intro x
    by_cases hx : x = w
    · subst hx
      rw [hE.fin x v hw, (hck.jF v y).2.1, (hM _ n).reductionTheoryField1.1, (hc.jF x _).2.1]
    · have hu : x.under (𝓞 k) ≠ v := fun e => hx (hsp x e)
      rw [hE.fin x (x.under (𝓞 k)) rfl, (hck.jF v y).2.2 _ hu, map_one, map_one, (hc.jF w _).2.2 x hx]

variable [Algebra k' k]

theorem sat_tr (hM : St_mat) (hb : AdeleComponentProperties k) (hb' : AdeleComponentProperties k') (hc : AdelicGLComponentProperties k n) (hc' : AdelicGLComponentProperties k' n) (X : Ext k k')
    (Y : Ext k' k) (hE : ExtensionEmbeddingProperties X (le_refl n)) (h1 : ∀ x : k, algebraMap k' k (algebraMap k k' x) = x)
    (h2 : ∀ x : k', algebraMap k k' (algebraMap k' k x) = x) (φ : G k' n → ℂ) (w : Pl k') (a : Multiset ℂ)
    (hs : Sat w φ a) : Sat (w.under (𝓞 k)) (fun g => φ (X.j le_rfl g)) a := by
  have hv : (w.under (𝓞 k)).under (𝓞 k') = w := under_under h2 w
  obtain ⟨hL, -⟩ := loc_inv hb hb' X Y h1 w _ rfl hv
  obtain ⟨-, hinv⟩ := loc_inv hb' hb Y X h2 _ w hv rfl
  have hsp : ∀ x : Pl k', x.under (𝓞 k) = w.under (𝓞 k) → x = w := fun x e => by
    rw [← under_under h2 x, e, hv]
  have hj := inclusion_finitePlace_embedding hM hc' hc X hE (rfl : w.under (𝓞 k) = _) hsp
  refine ⟨hs.1, fun κ hκ g => ?_, fun ϖ hϖ i hi g => ?_⟩
  · show φ (X.j le_rfl (g * finitePlaceEmbedding _ κ)) = φ (X.j le_rfl g)
    rw [map_mul, hj]
    exact hs.2.1 _ ((map_mem_integralGL_iff hb hb' hc hc' _ hL _).2 hκ) _
  · obtain ⟨hϖ', hsum⟩ := hecke_iso hb hb' hc hc' (X.loc w _ rfl) (Y.loc _ w hv) hL hinv (i := i) hϖ
      (fun h => φ (X.j le_rfl g * finitePlaceEmbedding w h)) (fun x hx h => by
        show φ (X.j le_rfl g * finitePlaceEmbedding w (h * x)) = _
        rw [map_mul, ← mul_assoc]; exact hs.2.1 x hx _)
    have := hs.2.2 _ hϖ' i hi (X.j le_rfl g)
    unfold hecke at this ⊢
    rw [q_eq h1 h2 w, ← this, ← hsum]
    refine finsum_mem_congr rfl fun y _ => ?_
    show φ (X.j le_rfl (g * finitePlaceEmbedding _ y.out)) = _
    rw [map_mul, hj]
end

end GeneralLinearForms.Proofs₂.QuadraticConjugateForms
