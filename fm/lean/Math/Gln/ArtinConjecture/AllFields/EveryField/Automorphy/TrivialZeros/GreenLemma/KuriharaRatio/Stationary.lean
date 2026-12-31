import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.GreenLemma.Existence
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Annihilation.WildBalancedCondition
import Gln.ArtinConjecture.AllFields.GaloisPoints.LargeLevels
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Cochains.StrictConditions
noncomputable section
namespace ArtinAllFields.EF.MC.GreenLemmaOverField.KuriharaRatioStationary
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing Gal Matrix
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {B : Base p} {F : Fld E} [B.Over F.G] {ι Λ Λ' A X : Type} [Fintype ι] [DecidableEq ι]
  [CommRing Λ] [IsCNL Λ] [CommRing Λ'] [IsCNL Λ'] [CommRing A] [CommRing X] {ρ : MatRep F.G ι Λ} {S T : F.Lev} {q : F.Prime}
  {f : Λ →+* A} {c c' : Conds B F ι A} {e w : ι → A}

theorem stable (T : F.Lev) : IsStable F.K (tames T) := (T.isLevel.1.diff (isLevel_pPlaces _).stable).stable

theorem eq_add (l : T ≤ S) (new : S.primes \ T.primes = {q}) : S = T.add q.place := by
  have r := Det.isReps_new T S
  refine SetLike.ext fun w => ⟨fun m => or_iff_not_imp_left.2 fun n => ?_, Or.rec (l ·) ?_⟩
  · obtain ⟨⟨v, m⟩, e⟩ := r.surj w ⟨m, n⟩
    exact Finset.mem_singleton.1 (new.le m) ▸ e
  · rintro ⟨g, m, rfl⟩; exact S.isLevel.stable g m _ (r.mem ⟨q, by simp [new]⟩).1

theorem green_spanned [PComplete p Λ] [IsLocalRing A] (h : ρ.IsRep Λ S.set) (reg : IsReg B f ρ) (sp : ∀ v i, Spanned f (cpt ρ v) (c v) (c' v i))
    (k : IsGreen ρ T q f c e w) : IsGreen ρ T q f c' e w := by
  let _ := f.toAlgebra
  obtain ⟨z, hz, b, hb, sat, r⟩ := k
  refine ⟨z, hz, b, hb, fun ⟨v, i⟩ => (Det.val_push ..).trans ?_, r⟩
  obtain ⟨a, ha⟩ := sp v i
  refine (Det.mval_eq_sum_of_on_eq_sum h (reg v) (M := A) ((IsSymbol.cocycle hb (fun g => stable T g g.2) hz).transport (B.loc F.K v.emb).toMonoidHom
    (B.loc F.K v.emb).continuous (fun _ m => m.elim) .id fun _ _ => rfl) ha).trans (Finset.sum_eq_zero fun l _ => smul_eq_zero_of_right _ ?_)
  exact (Det.val_push (c v l) (B.loc F.K v.emb) fun g => b (z, g • z)).symm.trans (sat ⟨v, l⟩)

variable (h : ρ.IsRep Λ (T.add q.place).set)
include h

theorem green_map (φ : Λ →+* Λ') [IsLocalHom φ] {f : Λ' →+* A} : IsGreen (ρ.map φ) T q f c e w ↔ IsGreen ρ T q (f.comp φ) c e w := by
  let _ := φ.toAlgebra
  let _ := f.toAlgebra
  let _ := (f.comp φ).toAlgebra
  have : IsScalarTower Λ Λ' A := .of_algebraMap_eq' rfl
  have : IsLocalHom (algebraMap Λ Λ') := ‹_›
  refine exists_congr fun z => and_congr_right' (exists_congr fun b => and_congr_left' ?_)
  exact ((h.base Λ').isSymbol_extend (K := F.K) Λ' (T.add q.place).isLevel.1 (stable T)).trans
    ⟨fun h => h.map (π' := ρ.tensor A) .id fun g x => matVec_map_algebraMap (R' := Λ') (ρ g) x,
      fun h => IsSymbol.map h .id fun g x => (matVec_map_algebraMap (R' := Λ') (ρ g) x).symm⟩

variable (deep : Deep q) (out : q ∉ T.primes) (cyc : IsCycles f ρ c)
include deep out cyc

theorem kills (k : IsGreen ρ T q f c ((ρ (tau q)).map f *ᵥ e - e) ((ρ (frob q)).map f *ᵥ e - e)) : xi f ρ (T.add q.place) c • e = 0 := by
  classical
  let _ := f.toAlgebra
  obtain ⟨z, hz, b, hb, sat, eτ, eφ⟩ := k
  have st (g : F.G) (z) (m : z ∈ tames T) : g • z ∈ tames T := stable T g g.2 z m
  obtain ⟨b', hb', eq⟩ := (SymbolUnion.bijOn (Z' := tames (T.add q.place)) (v := fun _ : Unit => q.place) (h.cobd (M := A)) st hz
    (fun w => ⟨fun m => m.1.imp (⟨·, m.2⟩) fun ⟨g, m, e⟩ => ⟨(), ⟨g, m⟩, e⟩, Or.rec (fun m => ⟨.inl m.1, m.2⟩) fun ⟨_, g, e⟩ =>
      ⟨.inr ⟨g, g.2, e⟩, e ▸ mt Place.smul_mem_pPlaces.1 deep.not_wild⟩⟩) (fun _ m => out (T.mem_primes.2 m.1)) fun _ _ _ _ => rfl).surjOn
    (a := (b, fun _ => e)) ⟨hb, fun _ g => (IsSymbol.cocycle hb st hz).eq_on_D (K := F.K) (h.cobd e) deep.marked.toIsOver eτ eφ⟩
  have hz' : z ∈ tames (T.add q.place) := ⟨.inl hz.1, hz.2⟩
  obtain ⟨-, -, n, D, u, P, -⟩ := Det.exists_model B h ⟨z, hz'⟩
  obtain ⟨w, H⟩ := Det.model_eq h P hz'
  obtain ⟨x, hx, rfl⟩ := (P A).surjOn hb'
  obtain ⟨e₁, e₂⟩ := Prod.mk.inj eq
  have : fromRows (D.map f) (Det.rows f u z c) *ᵥ x = 0 := by
    rw [fromRows_mulVec, show Det.rows f u z c *ᵥ x = _ from Det.mulVec_rows_eq_moduleFormValue u z c x]
    refine funext (Sum.rec (congrFun hx) fun i => Eq.trans ?_ ((Det.val_push ..).symm.trans (sat i)))
    simp only [← e₁, Set.indicator_of_mem (Set.mk_mem_prod hz (st _ _ hz))]; rfl
  rw [H f c cyc, mul_smul, ← show (u (q.place, z)).map f *ᵥ x = e from congrFun e₂ (), ← mulVec_smul, ← one_mulVec x, ← smul_mulVec _ 1, ← adjugate_mul,
    ← mulVec_mulVec, this]
  simp

open TrivSqZeroExt in
theorem slope [PComplete p Λ] (φ : A →+* X) (d : A →+ X) (mul : ∀ a b, d (a * b) = d a * φ b + φ a * d b) {s t : X} {Y : Matrix ι ι X} {e v ℓ : ι → X}
    (hτ : ∀ i l, φ (f (ρ (tau q) i l)) = (1 : Matrix ι ι X) i l) (hφ : ∀ i l, φ (f (ρ (frob q) i l)) = Y i l)
    (dτ : ∀ i l, d (f (ρ (tau q) i l)) = s * φ (f (ρ (tau q) i l))) (dφ : ∀ i l, d (f (ρ (frob q) i l)) = t * φ (f (ρ (frob q) i l)))
    (fix : Y *ᵥ e = e) (un : IsUnit (ℓ ⬝ᵥ e)) (k : IsGreen ρ T q (φ.comp f) (c.map φ) (s • e) (Y *ᵥ v + t • e - v)) :
    d (xi f ρ (T.add q.place) c) = 0 := by
  obtain ⟨Φ, Φ₁, Φ₂⟩ : ∃ Φ : A →+* DualNumber X, (∀ a, fst (Φ a) = φ a) ∧ ∀ a, snd (Φ a) = d a := by
    have : d 1 = 0 := by simpa using mul 1 1
    exact ⟨.mk' ⟨⟨fun a => inl (φ a) + inr (d a), by simp [this]⟩, fun a b => by ext <;> simp [mul, add_comm]⟩ fun a b => by ext <;> simp,
      fun _ => add_zero _, fun _ => zero_add _⟩
  let x (i) : DualNumber X := inl (e i) + inr (v i)
  have act {N : Matrix ι ι Λ} {Y : Matrix ι ι X} {t} (a : ∀ i l, φ (f (N i l)) = Y i l) (b : ∀ i l, d (f (N i l)) = t * φ (f (N i l))) (fix : Y *ᵥ e = e) :
      N.map (Φ.comp f) *ᵥ x - x = fun i => inr ((Y *ᵥ v + t • Y *ᵥ e - v) i) := by
    ext i
    · simpa [mulVec, dotProduct, fst_sum, x, Φ₁, a, sub_eq_zero] using congrFun fix i
    · simp [mulVec, dotProduct, snd_sum, x, Φ₁, Φ₂, a, b, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  have := kills h deep out (Annihilation.cycles_map cyc Φ) (e := x) <| by
    rw [act hτ dτ (one_mulVec _), act hφ dφ fix, fix, one_mulVec, one_mulVec, add_sub_cancel_left]
    obtain ⟨z, hz, b, hb, sat, eτ, eφ⟩ := k
    obtain ⟨j, hj, lin⟩ : ∃ j : X →+ DualNumber X, inr = j ∧ ∀ a y, j (φ a * y) = Φ a * j y :=
      ⟨(inrHom X X).toAddMonoidHom, rfl, fun a y => by ext <;> simp [Φ₁, mul_comm]⟩
    rw [← eτ, ← eφ, hj]
    suffices ∀ (Z : Type) [CommRing Z] (Φ : A →+* Z) (j : X →+ Z), (∀ a y, j (φ a * y) = Φ a * j y) →
      IsGreen ρ T q (Φ.comp f) (c.map Φ) (fun i => j (b (z, tau q • z) i)) fun i => j (b (z, frob q • z) i) from this _ Φ j lin
    intro Z _ Φ j lin
    let _ := (φ.comp f).toAlgebra
    let _ := (Φ.comp f).toAlgebra
    let l : X →ₗ[Λ] Z := ⟨j.toAddHom, fun a => lin (f a)⟩
    refine ⟨z, hz, fun t i => j (b t i), IsSymbol.map hb (l.compLeft ι) fun g y => funext fun i => by simp [mvec], fun i => ?_, rfl, rfl⟩
    have := congrArg j (sat i)
    rw [Conds.glue, Det.val_push, Conds.map, Det.val_map] at this ⊢
    simpa only [map_finsuppSum, lin, map_zero] using this
  rw [← map_xi] at this
  generalize xi f ρ (T.add q.place) c = Ξ at this
  have can {y : X} (h : ∀ i, y * e i = 0) : y = 0 := un.mul_left_eq_zero.1 (by simp [dotProduct, Finset.mul_sum, mul_left_comm y, h])
  have z : φ Ξ = 0 := can fun i => by simpa [x, Φ₁] using congrArg fst (congrFun this i)
  exact can fun i => by simpa [x, Φ₁, Φ₂, z] using congrArg snd (congrFun this i)

end ArtinAllFields.EF.MC.GreenLemmaOverField.KuriharaRatioStationary
