import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsCorollaries.LanglandsData
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsCorollaries.GenericSteps

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open QuaternionForms (WeilGroup spinChar)
open scoped Classical TensorProduct

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.RankinSelbergDefinitions (AdeleTopologyProperties)
open GeneralLinearForms.GodementJacquet (Mx TsF muM)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.Cuspidal (Eff Irred)
open GeneralLinearForms.Deligne (Weil IsArtinMap Constants IsDeligneLanglands)

variable {K : Type} [Field K] [NumberField K] [AdeleTopologyProperties K] {v : Pl K} {p : Nat.Primes} {t : K →+* PadicAlgCl p} {L : Pairs.Place v} {R : Family} {a : Weil t →ₜ* (kv v)ˣ} {ε : Constants} {par : Map v t}

namespace GenericLc
variable {n : ℕ} {π : Irr v n}
omit [AdeleTopologyProperties K] in
theorem generic_iff : π.Generic L.ψ ↔ π.toAdm.Generic L :=
  ⟨fun ⟨_, ⟨Λ, x, b, c⟩, d⟩ => ⟨Λ, fun e => d (by subst e; exact c), b⟩, fun ⟨Λ, b, c⟩ => have ⟨x, d⟩ := DFunLike.ne_iff.1 b
    ⟨_, ⟨Λ, x, c, rfl⟩, fun e => d (by simpa [WeightedShifting.coef] using congrFun e 1)⟩⟩
omit [AdeleTopologyProperties K] in
theorem left (W : St_weight t) {φ φ' : CompletionLanglandsSubgroup t → ℂ} {σ σ'} (b : Parts φ σ) (c : Parts φ' σ') (h : HasMaximalWeightInSupport (σ + σ')) : HasMaximalWeightInSupport σ := fun ψ τ d e => by
  obtain ⟨k, l, r⟩ := W.add _ _ _ _ d c
  obtain ⟨-, l', r'⟩ := W.add _ _ _ _ b c
  have := h _ _ k (by rw [l, l', e])
  linarith
theorem graded (H : Ctx L R a ε par) (π : Irr v n) : ∃ θ, Graded (par π) θ := (((s_slopes H.set.place).1 n _).1 (H.built.bijection.parameter π)).2.imp fun _ b => b.2
theorem whole (H : Ctx L R a ε par) (P : St_parts t) (G : St_polygon par) (W : St_weight t) (A : KeepsAllSupports par) {l} (h : π.LanglandsData False l) :
    ∀ σ, Parts (par π) σ → HasMaximalWeightInSupport σ → π.LanglandsData True l := by
  induction h with
  | one π τ x b c => exact fun _ _ _ => .one π τ x b c
  | cons h π τ τ' d l b b' c e _ i j =>
    intro σ hσ top
    have B := H.built.bijection
    have s : Slopes (par τ) {d.x} := DataLc.par_eq H b ▸ (DataLc.slopes_iff H (DataLc.tempered b) _).2 (by simp)
    have s' : Slopes (par τ') (Set.Ioi d.x) := DataLc.par_eq H b' ▸ (DataLc.slopes_iff H (DataLc.tempered b') _).2 c
    have sum := (B.langlands h π τ τ' d.x s s').1 e
    obtain ⟨σ₁, p₁, -⟩ := P.parts _ _ (B.parameter τ)
    obtain ⟨σ₂, p₂, -⟩ := P.parts _ _ (B.parameter τ')
    obtain ⟨k, fl, -⟩ := W.add _ _ _ _ p₁ p₂
    obtain rfl : σ = σ₁ + σ₂ := (P.parts _ _ (B.parameter π)).unique hσ (sum ▸ k)
    refine .cons h π τ τ' d l (i _ p₁ (left W p₁ p₂ top)) (j _ p₂ (left W p₂ p₁ (add_comm σ₁ σ₂ ▸ top))) c e fun _ => ?_
    obtain ⟨⟨I, ℓ, hI⟩, api⟩ := s_induced L _ _ _ h τ τ'
    obtain irr | ⟨ρ, sq, lt⟩ := G _ _ _ h τ τ' I ℓ d.x hI s s'
    · obtain ⟨ℓ', ne, jac⟩ := e
      obtain ⟨f, hf⟩ := (api I ℓ hI).frobenius π.toAdm ℓ' jac
      have f0 : f.toLinearMap ≠ 0 := fun z => ne (LinearMap.ext fun x => (hf x).symm.trans ((congrArg ℓ congr($z x)).trans (map_zero ℓ)))
      have bij : Function.Bijective f := ⟨π.injective (f.isIntertwining _ _) f0, (I.toIrr π.pos irr).surjective (f.isIntertwining _ _) f0⟩
      refine ⟨ℓ', (Set.BijOn.comp hI (Set.bijOn_univ.2 bij)).congr fun x _ => funext fun g => ?_⟩
      exact (congrArg ℓ (f.isIntertwining _ _ g x).symm).trans (hf _)
    · obtain ⟨σ', p', -⟩ := P.parts _ _ (B.parameter ρ)
      obtain ⟨θ, g⟩ := graded H ρ
      obtain ⟨θ', g'⟩ := graded H π
      have e' : flat σ' = flat (σ₁ + σ₂) := ((A _ ρ σ' p').2 _ _ h τ τ' I ℓ σ₁ σ₂ hI sq p₁ p₂).trans fl.symm
      have := W.balance _ _ _ _ _ _ p' hσ g g' e'
      have := lt θ θ' g (sum ▸ g')
      have := top _ _ p' e'
      exfalso; linarith
omit [AdeleTopologyProperties K] in
theorem pull {I Q : Adm v n} (g : I.ρ.IntertwiningMap Q.ρ) {Λ} (h : Q.Whittaker L Λ) : I.Whittaker L (Λ ∘ₗ g.toLinearMap) := fun u x b => (congrArg Λ (g.isIntertwining _ _ u x)).trans (h u _ b)
omit [AdeleTopologyProperties K] in
theorem up (Y : WhittakerHeredity L) {Q σ : Adm v n} (h : Q.Subquotient σ) (b : σ.Generic L) : Q.Generic L := by
  obtain ⟨τ, i, f, hi, hf⟩ := Adm.subquotient_iff.1 h
  obtain ⟨Λ, ne, c⟩ := b
  obtain ⟨Λ', d, e⟩ := Y.extend n Q τ i _ hi (pull f c)
  exact ⟨Λ', fun z => ne (LinearMap.ext <| hf.forall.2 fun x => (e x).symm.trans congr($z _)), d⟩
omit [AdeleTopologyProperties K] in
theorem iso (J : St_induce v) (Y : WhittakerHeredity L) {I : Adm v n} {S} {π' : Irr v n} (h : I.Product S) (b : π.Into I) (c : I.Subquotient π'.toAdm) (d : π.toAdm.Generic L) (d' : π'.toAdm.Generic L) : π.Iso π' := by
  obtain ⟨f, hf⟩ := b
  obtain ⟨Q, g, hg, ker, alt⟩ := J.quotient n I π.toAdm f
  refine (J.simple n π π').1 ((alt π' c).resolve_right fun s => ?_)
  obtain ⟨Λ₂, n₂, w₂⟩ := up Y s d'
  obtain ⟨Λ₁, n₁, w₁⟩ := d
  obtain ⟨Λ', w', e'⟩ := Y.extend n I π.toAdm f _ hf w₁
  obtain ⟨Λ, one⟩ := Y.one n I S h
  obtain ⟨x, rfl⟩ := (one _).1 w'
  obtain ⟨y, hy⟩ := (one _).1 (pull g w₂)
  have y0 : y ≠ 0 := fun z => n₂ (LinearMap.ext <| hg.forall.2 fun u => congr($hy u).trans (by simp [z]))
  refine n₁ (LinearMap.ext fun u => (e' u).symm.trans ?_)
  have : y * Λ (f u) = 0 := congr($hy (f u)).symm.trans ((congrArg Λ₂ ((ker _).2 ⟨u, rfl⟩)).trans (map_zero _))
  simp [(mul_eq_zero.1 this).resolve_left y0]
end GenericLc

open GenericLc in
theorem c_generic (H : Ctx L R a ε par) (P : St_parts t) (J : St_induce v) (T : St_theta par) (D : St_detect v) (Y : WhittakerHeredity L) (G : St_polygon par) (W : St_weight t)
    (S : KeepsSupports par) (A : KeepsAllSupports par) (data : GivesData par) n (π : Irr v n) σ : Parts (par π) σ → (π.Generic L.ψ ↔ ∃ l, π.LanglandsData True l) ∧ (π.Generic L.ψ ↔ HasMaximalWeightInSupport σ) := fun hσ => by
  have B := H.built.bijection
  have h₁ (ρ : Irr v n) τ (b : Parts (par ρ) τ) (c : HasMaximalWeightInSupport τ) : ∃ l, ρ.LanglandsData True l := (data n ρ).1.imp fun _ d => whole H P G W A d τ b c
  have h₂ (ρ : Irr v n) (b : ∃ l, ρ.LanglandsData True l) : ρ.toAdm.Generic L := b.elim (Y.whole n ρ)
  have h₃ (b : π.toAdm.Generic L) : HasMaximalWeightInSupport σ := by
    obtain ⟨φ, σ', c, d, e, top⟩ := W.ex n _ σ (B.parameter π) hσ
    obtain ⟨π', rfl⟩ := B.surjective φ π.pos c
    obtain ⟨S₁, s₁, e₁⟩ := (S n π σ hσ).1
    obtain ⟨S₂, s₂, e₂⟩ := (S n π' σ' d).1
    obtain ⟨I₁, p₁, i₁⟩ := J.support n π S₁ s₁
    obtain ⟨I₂, p₂, i₂⟩ := J.support n π' S₂ s₂
    have sq := D.same n I₂ I₁ π' (fun k ν h => have ⟨Θ, f, _⟩ := T.entire n k ν h; by rw [f _ _ p₁, f _ _ p₂, e₁, e₂, e]) ((J.order n I₂ _ I₂).1 i₂)
    have := (B.injective _ _).2 (iso J Y p₁ i₁ sq b (h₂ π' (h₁ π' σ' d top)))
    exact (P.parts n _ c).unique d (this ▸ hσ) ▸ top
  rw [generic_iff]
  exact ⟨⟨fun b => h₁ π σ hσ (h₃ b), h₂ π⟩, h₃, fun b => h₂ π (h₁ π σ hσ b)⟩

end GeneralLinearForms.LocalBijection
