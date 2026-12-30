import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.LanglandsGroupLocalParameters.CharacterCorrespondence
import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.LanglandsGroupLocalParameters.InertiaInvariantsFactor
import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.LanglandsGroupLocalParameters.RealWeilCharacters
import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.LanglandsGroupLocalParameters.ArtinSystems
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ArchimedeanParameters.Existence

open NumberField Filter Complex RamanujanSelberg Matrix Topology
open QuaternionForms (WeilGroup)
open QuaternionForms.Weil.Numbers (place res mem_place res_apply)
open GaussianFoundations.Lie (S3)
open GaussianFoundations.Motives (Qbar GalQ)
open Automorphic (IsChar)
open Automorphic.Curve (extend)
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Langlands
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Twisted
open LocalLanglandsTheory (Mat)

variable {M : Model} {dg : St_deg} {P : RealPlace M} {e : Qbar →+* ℂ} {he : ∀ w a, e (M.gal (P.ι w) a) = ac w (e a)} {A : ArchFamily}
  {K : Type} [Field K] [NumberField K] {ε : K →+* Qbar} {y : M.Z} {n : ℕ} {ρ : M.Z → Mat n} {φ : C(M.H K, ℂ)} {γ : Sys K}

section
variable (hy : ∀ a, M.gal y (M.ε K a) = ε a)
include hy

theorem factor (f : AsaiModelHypotheses M) (r : (datum dg P e he).IsRep ε ρ) (h : IsConjugateDualCharacter y ρ φ) (t : M.Tr φ γ) (v : Pl K) :
    (datum dg P e he).Factor ε ρ v ((lr γ v).map (pair (q v))) ∧ ∀ s, LocalLanglandsTheory.euler (q v) ((lr γ v).map (pair (q v))) s = eulerFactorPolynomial (lr γ v) (qs v s) := by
  have F (p : Nat.Primes) (s : K →+* PadicAlgCl p) (o : PlaceOf s v) := s_factor K p s v _ _ ((((f.named K).2 p s).2 v o).2 φ γ t)
  obtain ⟨p₀, t₀, o₀⟩ := (f.named K).1 v
  refine ⟨⟨(F _ _ o₀).1, fun p (x : M.Z) E E1 E2 hE σ m c z k hc => ?_⟩, (F _ _ o₀).2.1⟩
  obtain ⟨o, w, mw, d, rfl⟩ := (weil_iff v x _ _).1 k
  obtain ⟨c, rfl⟩ := S3.equivSU2.surjective c
  have H {g} (m : g ∈ CompletionLanglandsSubgroup (tt ε p x)) := H_loc (dg := dg) (he := he) hy f x m
  have one (τ) : (datum dg P e he).loc p x (res (io M p x) τ) 1 = x⁻¹ * M.j p (τ, 1) * x := by simpa using loc_eq (dg := dg) (he := he) x (τ, 1)
  refine (congrArg (fun z => (ρ z * E).trace) (loc_eq x (w, c))).trans ((F p _ o).2.2 n (fun g => ρ (x⁻¹ * M.j p g * x)) (((f.rules K).2.2.2 p).1.isOpen _).1
    (fun a ha b hb => (congrArg ρ (by simp [mul_assoc])).trans (r.mul _ _ (H ha) (H hb))) (fun a ha => r.unitary _ (H ha))
    (r.cont.comp (f := fun g : LG p => (x⁻¹ * M.j p g * x : M.Z)) (by fun_prop) fun a ha => H ha) (fun a ha => h.loc dg P he hy f x ha) E E1 E2 (fun X => (hE X).trans ?_) (w, c) mw m z d hc)
  constructor
  · intro a τ d m
    exact one τ ▸ a _ ((weil_iff v x _ _).2 ⟨o, τ, m, by simpa using d, rfl⟩)
  · intro a τ k
    obtain ⟨-, τ, m, d, rfl⟩ := (weil_iff v x _ _).1 k
    exact one τ ▸ a τ (by simpa using d) m

variable (hb : ∀ (x : M.Z) a, P.b K x a = e (M.gal x (M.ε K a)))
include hb

theorem emb_eq (x : M.Z) : (datum dg P e he).emb ε x = P.b K ↑(x * y) := RingHom.ext fun a => by
  rw [hb, map_mul, AlgEquiv.mul_apply, hy]; rfl

theorem H_arch (nt : P.Natural) (x : M.Z) (w) : (datum dg P e he).H ε (x⁻¹ * P.ι w * x : M.Z) ↔ (Outer w → ComplexEmbedding.IsReal ((datum dg P e he).emb ε x)) := by
  rw [H_iff hy, emb_eq hy hb, ← Arch.mem nt]
  simp [mul_assoc]

theorem arch (g : P.Gives A) (h : IsConjugateDualCharacter y ρ φ) (t : M.Tr φ γ) (x : M.Z) (w) (k : (datum dg P e he).H ε (x⁻¹ * P.ι w * x : M.Z)) :
    A ((datum dg P e he).emb ε x) γ w = conj (ρ (x⁻¹ * P.ι w * x)).trace := by
  rw [emb_eq hy hb]
  exact (g K φ γ t _ w).trans (h.ext hy x _ k)

theorem signs (nt : P.Natural) (g : P.Gives A) (a : IsArch (A (K := K))) (h : IsConjugateDualCharacter y ρ φ) (t : M.Tr φ γ) {μ} (s : FiniteCoverTheory.HasShifts (∑ τ, A τ γ) μ) : (datum dg P e he).Signs ε ρ μ := by
  intro r (x : Fin r → M.Z) hx un u l hu
  have same (z z' : M.Z) : (datum dg P e he).emb ε z = (datum dg P e he).emb ε z' ↔ (datum dg P e he).H ε (z⁻¹ * z' : M.Z) := by
    rw [emb_eq hy hb, emb_eq hy hb, Equiv.apply_eq_iff_eq, QuotientGroup.eq, H_iff hy]
    simp [mul_assoc]
  have := s_signs _ _ s _ (outer_j_bar u)
  rw [pos_j_bar hu, Finset.sum_apply, map_sum] at this
  refine (Fintype.sum_of_injective (fun i => (datum dg P e he).emb ε (x i)) (fun i j k => (un _ (hx j)).unique ((same _ _).1 k) ((same _ _).1 rfl)) _ _
    (fun τ k => ?_) fun i => ?_).trans this
  · rw [a.off τ γ _ ((M.aut K γ).2 ⟨φ, t⟩) (fun re => ?_) (outer_j_bar u), map_zero]
    obtain ⟨z, rfl⟩ : ∃ z : M.Z, (datum dg P e he).emb ε z = τ := ⟨((P.b K).symm τ).out * y⁻¹, by rw [emb_eq hy hb]; simp⟩
    obtain ⟨i, hi⟩ := (un z ((H_arch hy hb nt z quaternionJ₃).2 fun _ => re)).exists
    exact k ⟨i, (same _ _).2 hi⟩
  · rw [arch hy hb g h t _ _ ((H_arch hy hb nt _ _).2 fun _ => (H_arch hy hb nt _ quaternionJ₃).1 (hx i) outer_j), conj_conj, map_mul]
    rfl
end

theorem laws (f : AsaiModelHypotheses M) (un : Unique M) (nt : P.Natural) (hb : ∀ (x : M.Z) a, P.b K x a = e (M.gal x (M.ε K a))) (g : P.Gives A) (a : IsArch (A (K := K)))
    (ha : MainTheorems₃.HasArtin M.fam A K) (ε : K →+* Qbar) : (datum dg P e he).Laws ε := by
  obtain ⟨y, hy⟩ := exists_y M ε
  obtain ⟨api, -, T, -⟩ := f.rules K
  have back {n} {ρ : M.Z → Mat n} {φ} (h : IsConjugateDualCharacter y ρ φ) (z : M.Z) (k : (datum dg P e he).H ε z) : (ρ z).trace = conj (φ ⟨_, (H_iff hy z).1 k⟩) := by
    rw [h.2]; simp [mul_assoc]
  refine ⟨fun Y u s => ?_, fun n ρ r => ?_, fun n n' ρ ρ' r r' s z k => ?_, fun n ρ Y b v c s => ?_, fun n ρ Y l b i (x : M.Z) u ζ hu => ?_, fun n ρ r => ?_, fun n ρ Y b r i => ?_, ?_⟩
  · have hY : Has Y fun v => Classical.epsilon (Y.HasIsobaricSatakeParameters v) := ⟨u, s.mono fun v => Classical.epsilon_spec⟩
    obtain ⟨φ, t⟩ := (M.aut K _).1 (api.sat Y _ hY).1
    obtain ⟨ρ, r, h⟩ := exists_rep (dg := dg) (he := he) hy (T.dim φ _ Y t hY).1
    exact ⟨ρ, attached_of hy f h r t hY⟩
  · obtain ⟨φ, h⟩ := exists_isConjugateDualCharacter hy r
    obtain ⟨γ, t⟩ := M.sys K φ n h.1
    obtain ⟨Y, hY, -⟩ := api.full γ ((M.aut K γ).2 ⟨φ, t⟩)
    exact ⟨Y, attached_of hy f h r t hY⟩
  · obtain ⟨φ, h⟩ := exists_isConjugateDualCharacter hy r
    obtain ⟨φ', h'⟩ := exists_isConjugateDualCharacter hy r'
    obtain ⟨γ, t⟩ := M.sys K φ n h.1
    obtain ⟨γ', t'⟩ := M.sys K φ' n' h'.1
    obtain rfl := un K φ φ' γ' ((T.congr φ γ γ' t).2 ((s.and ((pin f t).and (pin f t'))).mono fun v ⟨⟨c, u, u'⟩, k, k'⟩ =>
      (k c ((unr_iff hy f h v c).1 u)).trans (k' c ((unr_iff hy f h' v c).1 u')).symm)) t'
    exact (back h z k).trans (back h' z k).symm
  · obtain ⟨φ, γ, h, t, hY⟩ := of_attached hy f b
    exact (unr_iff hy f h v c).2 fun _ _ o => good f t hY o s
  · obtain ⟨φ, γ, h, t, hY⟩ := of_attached hy f b
    have := arch hy hb g h t x (bar u) ((H_arch (dg := dg) (he := he) hy hb nt x _).2 fun o => absurd o (inner_bar u))
    refine ((conj_conj _).symm.trans (congrArg conj this.symm)).trans ?_
    rw [bar_exp hu, a.inf _ γ l _ (api.sat Y γ hY).1 ⟨Y, hY.2, i⟩, tx, map_multiset_sum, Multiset.map_map]
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun z _ => ?_)
    rw [Function.comp, LanglandsGroupStatements.ex, ← exp_conj]
    exact congrArg exp (Complex.ext (by simp) (by simp; ring))
  · obtain ⟨φ, h⟩ := exists_isConjugateDualCharacter hy r
    obtain ⟨γ, t⟩ := M.sys K φ n h.1
    obtain ⟨μ, s, m, S, C, η, Λ, h1, h2, h3, h4, h5, h6⟩ := a.gamma γ ((M.aut K γ).2 ⟨φ, t⟩)
    have F := factor hy f r h t
    exact ⟨_, μ, S, C, η, Λ, fun v => (F v).1, signs hy hb nt g a h t s, ⟨m, h1, h2, h3, h4, fun s k => by simpa only [fun v => (F v).2 s] using h6 s k⟩, h5⟩
  · obtain ⟨φ, γ, h, t, hY⟩ := of_attached hy f b
    have rk : Y.rank = n := Nat.cast_injective (R := ℂ) ((T.dim φ γ Y t hY).2.symm.trans h.1.map_one)
    obtain ⟨B, hB⟩ := s_artin M A K f un ha φ γ Y t hY r (rk ▸ i)
    refine ⟨B.image (M.gal y), fun (z : M.Z) k fx => ?_⟩
    have := back h z k
    rw [hB _ fun c hc => ?_, h.1.map_one, map_natCast] at this
    · exact congrArg Subtype.val (ArtinRepresentations₂.eq_one_of_trace ⟨ρ z, mem_unitaryGroup_iff'.2 (b.2.1.unitary z k)⟩ this)
    · have : M.gal z (M.gal y c) = M.gal y c := fx _ (Finset.mem_image_of_mem _ hc)
      change M.gal (y⁻¹ * z * y) c = c
      rw [map_mul, map_mul, map_inv, AlgEquiv.mul_apply, AlgEquiv.mul_apply, this, AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply]
  · obtain ⟨s, κ, i, -, ⟨θ, h1, h2, h3⟩, -⟩ := Weil.sep K K
    exact ⟨θ, s, h1, .of_forall fun v => ⟨_, h2 v⟩, i, h3⟩

theorem datum_compatibility (f : AsaiModelHypotheses M) (nt : P.Natural) (hb : ∀ (K : Type) [Field K] [NumberField K] (x : M.Z) a, P.b K x a = e (M.gal x (M.ε K a))) (g : P.Gives A)
    (a : ∀ (K : Type) [Field K] [NumberField K], IsArch (A (K := K))) (uR : EndRec) (uA : ArchUnique) : LocalParameterCompatibility (datum dg P e he) := by
  refine ⟨M.e, fun p c => mem_place, fun K _ _ ε n ρ Y γ b hY (x : M.Z) => ?_⟩
  obtain ⟨y, hy⟩ := exists_y M ε
  obtain ⟨api, -, T, -⟩ := f.rules K
  obtain ⟨φ, δ, h, t, hδ⟩ := of_attached hy f b
  obtain ⟨wa, s⟩ := api.sat Y γ hY
  replace t : M.Tr φ γ := (T.congr φ δ γ t).2 ((hδ.2.and hY.2).mono fun v k => (s v _ k.1).symm.trans (s v _ k.2))
  refine ⟨fun R i p c σ fx k => ?_, fun A' i u w => ⟨fun k => ?_, fun k m => ?_⟩⟩
  · obtain rfl : res (io M p x) c.1 = σ := AlgEquiv.ext fun z => (io M p x).injective ((res_apply _ _ z).trans (k z).symm)
    have m : c ∈ CompletionLanglandsSubgroup (tt ε p x) := (mem_fixer_iff_restriction_fixes _ c).2 fx
    obtain ⟨R₀, -, u⟩ := uR
    refine (((u K).2.2.2 R i p _ γ wa c m).trans ((u K).2.2.2 _ f.isRec p _ γ wa c m).symm).trans ?_
    rw [loc_eq, ← h.loc dg P he hy f x m]
    exact congrFun (f.well K φ γ t p _) c
  · obtain rfl : w = bar u := Subtype.ext (Units.ext k)
    rw [uA K A' _ i (a K) _ γ wa]
    exact arch hy (hb K) g h t x _ ((H_arch hy (hb K) nt x _).2 fun o => absurd o (inner_bar u))
  · obtain rfl : w = quaternionJ₃ * bar u := Subtype.ext (Units.ext k)
    rw [uA K A' _ i (a K) _ γ wa, arch hy (hb K) g h t x _ ((H_arch hy (hb K) nt x _).2 fun _ => (H_arch hy (hb K) nt x quaternionJ₃).1 m outer_j), map_mul]
    rfl

end GeneralLinearForms.Langlands
