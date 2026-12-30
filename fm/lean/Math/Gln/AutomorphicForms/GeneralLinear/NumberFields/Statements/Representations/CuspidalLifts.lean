import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Representations.SatoTate

open NumberField Filter RamanujanSelberg Matrix
open GeneralLinearForms.Link GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Cuspidal
open GeneralLinearForms.LanglandsGroupStatements (IsWeaklyAutomorphic)
namespace GeneralLinearForms.MainStatements₂
namespace Cusps
variable {K : Type} [Field K] [NumberField K]

theorem schur {Γ : Type} [Group Γ] [TopologicalSpace Γ] {d : ℕ} {r : UnitaryRep Γ d} (h : Simple fun g => (r g).val) : LanglandsGroupStatements.Schur r := by
  refine ⟨h.1, fun M c => ?_⟩
  have : Nonempty (Fin d) := ⟨⟨0, h.1⟩⟩
  obtain ⟨z, hz⟩ := Module.End.exists_eigenvalue (toLin' M)
  have := (h.2 (Module.End.eigenspace (toLin' M) z) fun g x m => ?_).resolve_left hz
  · refine ⟨z, toLin'.injective (LinearMap.ext fun x => ?_)⟩
    simpa using Module.End.mem_eigenspace_iff.1 (this ▸ Submodule.mem_top : x ∈ Module.End.eigenspace (toLin' M) z)
  · rw [Module.End.mem_eigenspace_iff, toLin'_apply] at m ⊢
    rw [mulVec_mulVec, (c g).eq, ← mulVec_mulVec, m, mulVec_smul]

theorem single (π : CuspidalRep K) : Isobaric.roots {π} = π.roots := funext fun _ => Multiset.singleton_bind _ _

variable (s : IsobaricSumProperties K)
include s
theorem good (P : Isobaric K) : ∀ᶠ v in cofinite, Satake P v (P.roots v) := (s.has P).1.2.mono fun v => (s.sat P v _).1
theorem cu (π : CuspidalRep K) : IsCuspidalSystem π.roots := (s.cu {π} _ (single π).eventuallyEq).1.2 rfl
theorem card {P : Isobaric K} {γ} (h : P.roots =ᶠ[cofinite] γ) : P.card = 1 ↔ IsCuspidalSystem γ := (s.cu P γ h).1.symm
theorem eq_iff {P Q : Isobaric K} {γ δ} (h : P.roots =ᶠ[cofinite] γ) (k : Q.roots =ᶠ[cofinite] δ) : P = Q ↔ γ =ᶠ[cofinite] δ :=
  ⟨fun e => h.symm.trans (e ▸ k), fun e => s.foundations.unique _ _ (h.trans (e.trans k.symm))⟩
theorem both {P Q : Isobaric K} {γ δ} (h : P.roots =ᶠ[cofinite] γ) (k : Q.roots =ᶠ[cofinite] δ) (α) :
    Member α γ ∧ Member α δ ↔ ∃ π ∈ P, π ∈ Q ∧ π.roots =ᶠ[cofinite] α := by
  rw [(s.cu P γ h).2, (s.cu Q δ k).2]
  refine ⟨fun ⟨⟨π, m, e⟩, π', m', e'⟩ => ⟨π, m, ?_, e⟩, fun ⟨π, m, m', e⟩ => ⟨⟨π, m, e⟩, π, m', e⟩⟩
  rwa [Multiset.singleton_inj.1 ((eq_iff s (single π).eventuallyEq (single π').eventuallyEq).2 (e.trans e'.symm))]

variable (lr : Local.LocalRootRules K) (l : CuspidalRepLevelProperties K) (li : Lifts K)
include lr in
theorem exists_cuspidalRep_of_cuspidal {γ : Sys K} (h : IsCuspidalSystem γ) : ∃ π : CuspidalRep K, π.roots =ᶠ[cofinite] γ := by
  obtain ⟨f, hf⟩ := id h
  have e := s.ex γ (lr.sat ⟨1, fun _ => f, 0⟩ γ ⟨by simp [RealIsobaricSum.Unitary], hf.mono fun v k => ⟨fun _ => γ v, fun _ => k, by simp⟩⟩).1
  obtain ⟨π, hπ⟩ := Multiset.card_eq_one.1 ((card s e).2 h)
  exact ⟨π, single π ▸ hπ ▸ e⟩
include li
theorem tensor_ae {P Q : Isobaric K} {γ δ} (h : P.roots =ᶠ[cofinite] γ) (k : Q.roots =ᶠ[cofinite] δ) : (tensor P Q).roots =ᶠ[cofinite] fun v => ten (γ v) (δ v) := by
  filter_upwards [good s P, good s Q, h, k] with v a b h k using h ▸ k ▸ (li.of_tensor P Q v _ _ a b).2
theorem endo_ae (π : CuspidalRep K) : (tensorDual₂ π).roots =ᶠ[cofinite] Cuspidal.tensorDualSystem π.roots :=
  tensor_ae s li (single π).eventuallyEq ((good s {π}).mono fun v h => single π ▸ (li.of_dual _ v _ h).2)
theorem sym_ae (k) (π : CuspidalRep K) : (symPow k π).roots =ᶠ[cofinite] symmetricPowerSystem k π.roots := (good s {π}).mono fun v h => single π ▸ (li.of_powers π k v _ h).1.2
theorem alt_ae (k) (π : CuspidalRep K) : (altPow k π).roots =ᶠ[cofinite] exteriorPowerSystem k π.roots := (good s {π}).mono fun v h => single π ▸ (li.of_powers π k v _ h).2.2
omit s in
theorem one_ae : (one K).roots =ᶠ[cofinite] ch 1 := .of_forall fun v => (li.of_one v).2

include lr
theorem adjointCuspidal_iff_roots (π : CuspidalRep K) : π.AdjointCuspidal ↔ IsAdjointLiftCuspidal π.roots := by
  have k (α : CuspidalRep K) {a} (e : α.roots =ᶠ[cofinite] a) : tensorDual₂ π = one K + {α} ↔ Cuspidal.tensorDualSystem π.roots =ᶠ[cofinite] ch 1 + a := eq_iff s (endo_ae s li π) <| by
    filter_upwards [e, one_ae li] with v e o
    rw [Pi.add_apply, ← e, ← o, ← single α]
    exact Multiset.add_bind ..
  exact ⟨fun ⟨α, h⟩ => ⟨_, cu s α, (k α .rfl).1 h⟩, fun ⟨_, c, h⟩ => let ⟨α, e⟩ := exists_cuspidalRep_of_cuspidal s lr c; ⟨α, (k α e).2 h⟩⟩

include l
theorem selfTw {P : Isobaric K} {γ} (h : P.roots =ᶠ[cofinite] γ) : SelfTwist P ↔ SelfTw γ := by
  have := (Main.Top.numberFieldPlaces_residueCard_holds K).2.1
  have k (η : CuspidalRep K) (e) (a : η.roots =ᶠ[cofinite] ch e) : {η} ≠ one K ∧ tensor P {η} = P ↔ ¬ e =ᶠ[cofinite] 1 ∧ tw γ e =ᶠ[cofinite] γ := by
    rw [← single] at a
    refine and_congr (not_congr ((eq_iff s a (one_ae li)).trans (eventually_congr (.of_forall fun v => Multiset.singleton_inj)))) (eq_iff s ((tensor_ae s li h a).trans (.of_forall fun v => ?_)) h)
    simp [ten, ch, tw, Multiset.bind_singleton]
  constructor
  · rintro ⟨η, n, x⟩
    have a : η.roots =ᶠ[cofinite] ch fun v => (η.roots v).sum := (Sato.good l η).mono fun v h => by
      obtain ⟨z, hz⟩ := Multiset.card_eq_one.1 (h.1.1.trans n)
      simp [hz, ch]
    exact ⟨_, (card s (P := {η}) (single η ▸ a)).1 rfl, (k η _ a).1 x⟩
  · rintro ⟨e, c, x⟩
    obtain ⟨η, a⟩ := exists_cuspidalRep_of_cuspidal s lr c
    obtain ⟨v, h, h'⟩ := (a.and (Sato.good l η)).exists
    exact ⟨η, h'.1.1.symm.trans (by rw [h]; rfl), (k η e a).2 x⟩

theorem core (pw : ∀ (f : Form K) γ, HasSatakeSystem f γ → Powers f.n γ) (pr : ∀ γ γ' : Sys K, IsCuspidalSystem γ → IsCuspidalSystem γ' →
    ((IsCuspidalSystem fun v => ten (γ v) (γ' v)) ↔ ∀ α, Member α (Cuspidal.tensorDualSystem γ) → Member α (Cuspidal.tensorDualSystem γ') → α =ᶠ[cofinite] ch 1)) (π : CuspidalRep K) : CuspidalityCriterion π := by
  have p : Powers π.n π.roots := pw π.form _ ((Sato.good l π).mono fun _ h => h.1)
  have hl : ExactTransfers.HasIsobaricInfinitesimalCharacter₂ π.roots π.exponents := by
    have := (s.has {π}).2.2
    rwa [single, show Isobaric.exponents {π} = π.exponents from funext fun _ => Multiset.singleton_bind _ _] at this
  have sy k := card s (sym_ae s li k π)
  have al k := card s (alt_ae s li k π)
  refine ⟨fun π' => ?_, ?_, fun j k h => ?_, fun n k h => ?_, fun n h => ?_, fun n a m r P i h => ?_, fun h => ?_⟩
  · rw [card s (tensor_ae s li (single π).eventuallyEq (single π').eventuallyEq), pr _ _ (cu s π) (cu s π')]
    have b := both s (endo_ae s li π) (endo_ae s li π')
    have o (α : CuspidalRep K) := eq_iff s (single α).eventuallyEq (one_ae li)
    refine ⟨fun h α m m' => (o α).2 (((b _).2 ⟨α, m, m', .rfl⟩).elim (h _)), fun h a m m' => ?_⟩
    obtain ⟨α, m, m', e⟩ := (b a).1 ⟨m, m'⟩
    exact e.symm.trans ((o α).1 (h α m m'))
  · rw [adjointCuspidal_iff_roots s lr li, sy, al, p.adjoint]
  · simp only [sy, al]
    exact ⟨p.symDown j k h, p.altDown j k h⟩
  · rw [sy, sy, p.sym _ hl n k h]
  · simpa only [Ne, sy] using p.scalar _ hl n h
  · exact (card s .rfl).2 ((p.every _ hl n ((adjointCuspidal_iff_roots s lr li π).1 a)).2 m r _ (schur i) h)
  · obtain ⟨a, b, c⟩ := p.two h
    simp only [sy, selfTw s lr l li (sym_ae s li _ π), selfTw s lr l li (single π).eventuallyEq]
    exact ⟨a, b, fun k h => (c k h).2 _ hl⟩

end Cusps
open Cusps in
theorem s_cuspidal : St_cuspidal := fun S li _ K _ _ => by
  refine ⟨fun E N _ _ _ _ _ _ _ ne π => ?_, core (S.sum K) ((MainTheorems₃.analytic S.t).systems K) (S.level K) (li K) (joinCusp S.t K).2.1 ((joinMackey S.t).2 K)⟩
  have wa := ((S.sum E).has {π}).2.1
  have up (F : IntermediateField K N) (x : E →+* F) : (along x {π}).roots =ᶠ[cofinite] Cuspidal.along x (Isobaric.roots {π}) :=
    letI := x.toAlgebra; (S.sum F).ex _ ((S.par.localTransfers E F).2 _ wa).1
  refine (card (S.sum K) ((S.sum K).ex _ ((S.par.localTransfers K E).1 _ wa).1)).trans (((joinMackey S.t).1 K E N ne _ wa).trans ?_)
  rw [and_iff_right ((card (S.sum E) .rfl).1 rfl)]
  refine forall₅_congr fun F x y _ _ => ?_
  simp only [both (S.sum F) (up F _) (up F _)]
  exact ⟨fun h α m m' => h ⟨_, α, m, m', .rfl⟩, fun h ⟨_, α, m, m', _⟩ => h α m m'⟩
end GeneralLinearForms.MainStatements₂
