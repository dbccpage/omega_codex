import Gln.AutomorphicForms.GeneralLinear.NumberFields.ClassFieldTheory.WeilForms.Lemmas
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Cuspidality.CharactersAndSystems
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.AsaiLifts.Main

open NumberField Filter RamanujanSelberg Matrix
open GaussianFoundations.Motives (Qbar)
open QuaternionForms (WeilGroup)
open SemidirectProduct (inr)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.WeilForms
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Twisted GeneralLinearForms.Main.Top GeneralLinearForms.Twisted.AsaiFrobeniusLemmas

namespace WeilFormLifts
variable {K N E : Type} [Field K] [NumberField K] [Field N] [NumberField N] [Algebra K N] [Field E] [NumberField E] {F : Pre} {w w' : F.W} {p : Nat.Primes}

theorem sep (h2 : St_hecke) {c c' : IC E} (h : ∀ χ : IC E →ₜ* Circle, (χ c : ℂ) = χ c') : c = c' := by
  have o : ∀ χ : IC E →ₜ* Circle, χ (c / c') = 1 := fun χ => by rw [map_div, Circle.ext (h χ), div_self']
  by_contra n
  obtain ⟨χ, a, -⟩ := h2.1 (IC E) (.mk' (fun c => .ofAdd (GaussianFoundations.Ideles.pos c)) GaussianFoundations.Ideles.pos_mul) ⊥
    (isProperMap_iff_isCompact_preimage.2 ⟨GaussianFoundations.Ideles.continuous_pos, fun _ => GaussianFoundations.Ideles.instFacts.5⟩) (fun t => ⟨_, GaussianFoundations.Ideles.pos_real t⟩)
    isClosed_singleton ((commutator_eq_bot_iff_center_eq_top _).2 CommGroup.center_eq_top).le (c / c') (by simpa [div_eq_one] using n)
  exact a (o χ)

def Same (w w' : F.W) : Prop := F.gal w' = F.gal w ∧ ∀ (E : Type) [Field E] [NumberField E] (j : E →+* Qbar), w ∈ F.H j → F.a j w' = F.a j w

theorem mem {j : E →+* Qbar} (h : F.gal w' = F.gal w) (a : w ∈ F.H j) : w' ∈ F.H j := Pre.mem_H.2 (h ▸ Pre.mem_H.1 a)

theorem same (h2 : St_hecke) {R : Family} {e : Qbar →+* PadicAlgCl p} {g} (a : F.Matches R e g w) (b : F.Matches R e g w') : Same w w' :=
  have k : F.gal w' = F.gal w := AlgEquiv.ext fun x => e.injective ((b.1 x).trans (a.1 x).symm)
  ⟨k, fun E _ _ j h => sep h2 fun χ => (b.2 E j χ (mem k h)).trans (a.2 E j χ h).symm⟩

theorem sameInf (h2 : St_hecke) {A : ArchFamily} {e : Qbar →+* ℂ} {g} (a : F.MatchesInf A e g w) (b : F.MatchesInf A e g w') : Same w w' :=
  have k : F.gal w' = F.gal w := AlgEquiv.ext fun x => e.injective ((b.1 x).trans (a.1 x).symm)
  ⟨k, fun E _ _ j h => sep h2 fun χ => (b.2 E j χ (mem k h)).trans (a.2 E j χ h).symm⟩

theorem mem_iff {R : Family} {e : Qbar →+* PadicAlgCl p} {g} (a : F.Matches R e g w) (j : E →+* Qbar) : w ∈ F.H j ↔ g ∈ CompletionLanglandsSubgroup (e.comp j) := by
  rw [Pre.mem_H, mem_embeddingStabilizer_iff_forall]
  exact forall_congr' fun x => by rw [RingHom.comp_apply, ← a.1, e.injective.eq_iff]

variable [IsGalois K N] {D : Datum K N} {i : N →+* Qbar} {m : ℕ} (r : Param (F.WeilFormLGroup D i) m) {G G' : F.WeilFormLGroup D i}

theorem conj (h11 : St_class) (W : F.IsWeil) (s : Same G.1.2 G'.1.2) {t : ∀ k, D.X k → ℕ → ℂ} (a : ∀ k (x : D.X k) (n : ℕ), G.1.1.right ^ n • x = x → cycleEntryTrace G.1.1 k x n = t k x n)
    (b : ∀ k (x : D.X k) (n : ℕ), G'.1.1.right ^ n • x = x → cycleEntryTrace G'.1.1 k x n = t k x n) : IsConj (r G) (r G') := by
  obtain ⟨E, _, _, j, hj, h⟩ := h11 F W K N D i m r G
  obtain ⟨o, h⟩ := h _ (mem s.1 hj) (s.2 E j hj)
  exact h G' rfl fun k x n e => (a k x n e).trans (b k x n (by rwa [Pre.Over.unique G'.2 o])).symm

theorem trace {U V : UnitaryMatrixGroup₂ m} (h : IsConj U V) : U.val.trace = V.val.trace := Par.trace_conj (.id _) h

variable {M : Model} {θ : M.Z →ₜ* F.W} {e : Qbar →+* PadicAlgCl p}

theorem isLocal (h2 : St_hecke) (h4 : St_local) (T : Tied M F θ) (B : F.Basic) {g : LG p} (a : F.Matches M.fam e g w) {d : ℕ} (hd : WeilGroup.deg g.1 = d) : F.IsLocal e d w := by
  intro E _ _ j v hw hv
  obtain ⟨x, hx⟩ := (((liftingCondition M).rules E).2.2.2 p).1.all e
  obtain ⟨b, c⟩ := h4 M F θ T B p e x hx
  exact (c E j v d _ hv).1 ⟨g, (mem_iff a j).1 hw, hd, (same h2 a (b g)).2 E j hw⟩

theorem exists_match (h4 : St_local) (h11 : St_class) (T : Tied M F θ) (W : F.IsWeil) {d : ℕ} (a : F.IsLocal e d G.1.2) :
    ∃ (g : LG p) (G' : F.WeilFormLGroup D i), WeilGroup.deg g.1 = d ∧ ActsAs₂ (e.comp i) g G.1.1.right ∧ G'.1.1 = G.1.1 ∧ F.Matches M.fam e g G'.1.2 ∧ IsConj (r G) (r G') := by
  obtain ⟨E, _, _, j, hj, h⟩ := h11 F W K N D i m r G
  obtain ⟨x, hx⟩ := (((liftingCondition M).rules E).2.2.2 p).1.all e
  obtain ⟨b, c⟩ := h4 M F θ T W.1.basic p e x hx
  obtain ⟨v, hv⟩ := (((liftingCondition M).named E).2 p (e.comp j)).1
  obtain ⟨g, hg, hd, k⟩ := (c E j v d _ hv).2 (a E j v hj hv)
  obtain ⟨o, h⟩ := h _ ((mem_iff (b g) j).2 hg) k
  exact ⟨g, ⟨(G.1.1, θ (x⁻¹ * M.j p g * x)), o⟩, hd, fun y => (congrArg e (o y)).trans ((b g).1 _), rfl, b g, h _ rfl fun _ _ _ _ => rfl⟩
end WeilFormLifts
open WeilFormLifts

theorem s_lifts (c : Cuspidal.St_char) (m : Cuspidal.St_mem) (h2 : St_hecke) (h4 : St_local) (h11 : St_class) (h13 : St_param) : St_lifts := by
  intro M P A F θ ex n gv T W K N _ _ _ _ _ _ D i
  have fd := liftingCondition M
  have br := (s_cls wreathRulesAndCycleRepresentatives_holds s_dec M fd (s_par wreathRulesAndCycleRepresentatives_holds M fd)).1 K N D
  obtain ⟨Ψ, on, fin, inf⟩ := h13 M P A F θ n gv T W K N D i
  refine ⟨fun p e Q a ht good => ?_, fun p e => (fin p e).elim fun J h => ⟨Ψ.comp J, fun g => (h g).1⟩, fun e g o => (inf e g o).elim fun u h => ⟨_, h.1⟩,
    Ψ.toMonoidHom.range, fun w hw => (on w hw).elim fun u h => ⟨_, ⟨u, rfl⟩, h⟩, fun d r => ?_⟩
  · obtain ⟨J, hJ⟩ := fin p e
    obtain ⟨g, hg, hd⟩ := (((fd.named K).2 p _).2 _ (s_dec K N p _ Q ht).1).1.2
    have v := (hJ ⟨g, hg⟩).1
    exact ⟨_, ht, ⟨a, good, (br p _ Q a 1 g _ ht good (by simpa using hd) v.1.1).1 v.1⟩, isLocal h2 h4 T W.1.basic v.2 hd⟩
  obtain ⟨φ, γ, tφ, eφ⟩ := Cuspidal.CharactersAndSystems.sys (φ := Cuspidal.trc (r.comp Ψ)) ⟨d, ModelCorollaries.Statement.isChar_mat (r.comp Ψ)⟩
  obtain ⟨Y, hY, sph⟩ := fd.sph K γ ((M.aut K γ).2 ⟨φ, tφ⟩)
  have vc : ∀ {p : Nat.Primes} {e : Qbar →+* PadicAlgCl p} {g} {G G' : F.WeilFormLGroup D i}, Pre.Val M.fam e g G → Pre.Val M.fam e g G' → IsConj (r G) (r G') :=
    fun a b => conj r h11 W (same h2 a.2 b.2) a.1.2 b.1.2
  refine ⟨Y, γ, ⟨⟨hY, by simpa [eφ, Cuspidal.trc] using ((fd.rules K).2.2.1.dim _ _ _ tφ hY).2.symm⟩, fun p e Q G ⟨ht, ⟨a, good, cls⟩, lc⟩ => ?_, fun p e g G v => ?_, fun e g G v => ?_⟩, ?_⟩
  · obtain ⟨J, hJ⟩ := fin p e
    replace sph := sph p _ _ (s_dec K N p _ Q ht).1
    let t := e.comp i
    let l := Ψ.comp J
    have hl : ∀ g, Pre.Val M.fam e (Subtype.val g) (l g) := fun g => (hJ g).1
    have tl : ∀ g, M.fam (t.comp (algebraMap K N)) γ (Subtype.val g) = (r (l g)).val.trace := fun g => ((hJ g).2 φ γ tφ).trans (congrFun eφ _)
    clear_value l
    beta_reduce at sph
    have zero : ∀ (g : LG p) τ, WeilGroup.deg g.1 = 0 → ActsAs₂ t g τ → D.Value M.fam t g (inr τ) := fun g τ d h => by
      refine (br p t Q a 0 g (inr τ) ht good (by simpa using d) h).2 ⟨(fr_iff s_dec ht τ 0).2 ⟨g, by simpa using d, h⟩, fun i x k e _ he => ?_⟩
      obtain rfl : e = 0 := by simpa [(one_lt _).ne'] using he.symm
      rw [cycleEntryTrace, ← map_pow, SemidirectProduct.left_inr]
      simp [FunctorialLifts₂.ps, card (good i x)]
    have kill : (∀ I, Pre.IsInertia e I → r I = 1) ↔ ∀ g, WeilGroup.deg (Subtype.val g).1 = 0 → r (l g) = 1 := by
      refine ⟨fun k g d => ?_, fun k I hI => ?_⟩
      · let I : F.WeilFormLGroup D i := ⟨(inr (l g).1.1.right, (l g).1.2), (l g).2⟩
        have := vc (hl g) (G' := I) ⟨zero _ _ d (hl g).1.1, (hl g).2⟩
        rwa [k I ⟨rfl, isLocal h2 h4 T W.1.basic (hl g).2 d⟩, isConj_one_left] at this
      · obtain ⟨g, G', d, h, e', mt, cj⟩ := exists_match r h4 h11 T W hI.2
        have e'' : G'.1.1 = inr I.1.1.right := e'.trans (SemidirectProduct.ext hI.1 rfl)
        have := cj.trans (vc ⟨e'' ▸ zero g _ d h, mt⟩ (hl ⟨g, lies_mem h⟩))
        rwa [k _ d, isConj_one_left] at this
    rw [kill]
    have back : (∀ g, WeilGroup.deg (Subtype.val g).1 = 0 → r (l g) = 1) → Y.HasIsobaricSatakeParameters (Q.under (𝓞 K)) (r G).val.charpoly.roots := fun k => (sph _).2 fun g hg j d => by
      obtain ⟨g₁, G', d₁, h₁, e', mt, cj⟩ := exists_match r h4 h11 T W lc
      have v := (br p t Q a 1 g₁ _ ht good (by simpa using d₁) h₁).2 cls
      lift g to CompletionLanglandsSubgroup (t.comp (algebraMap K N)) using hg
      lift g₁ to CompletionLanglandsSubgroup (t.comp (algebraMap K N)) using lies_mem h₁
      have d₀ : WeilGroup.deg ((g₁ ^ j)⁻¹ * g).1.1 = 0 := by
        have e : WeilGroup.deg (g₁ ^ j).1.1 + WeilGroup.deg ((g₁ ^ j)⁻¹ * g).1.1 = WeilGroup.deg (g₁ ^ j * ((g₁ ^ j)⁻¹ * g)).1.1 := rfl
        rw [mul_inv_cancel_left, d, Good.deg_pow d₁] at e
        simpa using e
      rw [tl, ← mul_inv_cancel_left (g₁ ^ j) g, map_mul, map_mul, k _ d₀, mul_one, map_pow, map_pow, ← trace ((cj.trans (vc ⟨e' ▸ v, mt⟩ (hl g₁))).pow j), ← uni_pow]
      rfl
    refine fun b => ⟨fun h => ?_, fun ⟨e, k⟩ => e ▸ back k⟩
    have k : ∀ g, WeilGroup.deg (Subtype.val g).1 = 0 → r (l g) = 1 := fun g d => ArtinRepresentations₂.eq_one_of_trace _ <| by
      rw [← tl, (sph b).1 h g g.2 0 (by simpa using d), ← (sph b).1 h 1 (Subgroup.one_mem _) 0 (by simp)]
      simpa using tl 1
    have A := ((fd.rules K).1.sat Y γ hY).2
    exact ⟨(A _ _ h).symm.trans (A _ _ (back k)), k⟩
  · obtain ⟨J, hJ⟩ := fin p e
    obtain ⟨a, b⟩ := hJ ⟨g, lies_mem v.1.1⟩
    exact ((b φ γ tφ).trans (congrFun eφ _)).trans (trace (vc a v))
  · obtain ⟨u, a, b⟩ := inf e g fun o => RingHom.ext fun y => by
      have := (v.1.1 _).symm.trans (congrArg _ (G.1.1.right.commutes y))
      rwa [ac, ite_eq_left o] at this
    exact ((b φ γ tφ).trans (congrFun eφ _)).trans (trace (conj r h11 W (sameInf h2 a.2 v.2) a.1.2 v.1.2))
  · rw [((m M K).cu γ).2 Y hY, (Cuspidal.characterSystemCorrespondenceAllFields_holds c (m M) M P ex K).cu φ γ tφ, eφ, ((c _).schur _ _).1]
    exact and_congr_right fun _ => forall_congr' fun X => imp_congr_left ⟨fun h G ⟨u, e⟩ => e ▸ h u, fun h u => h _ ⟨u, rfl⟩⟩

end GeneralLinearForms.WeilForms
