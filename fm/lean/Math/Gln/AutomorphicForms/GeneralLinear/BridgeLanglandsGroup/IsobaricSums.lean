import Gln.AutomorphicForms.GeneralLinear.BridgeLanglandsGroup.WeilGroups

open NumberField IsDedekindDomain Filter Topology Matrix
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.CompletedLFunctionComparison
open GeneralLinearForms.RamanujanBridge GeneralLinearForms.AdelicTransferComparison GeneralLinearForms.QuarticTwistFamilies
open LocalLanglandsTheory (Qb GQ)

variable {C Ω E T : Type} [CommRing C] [CommRing Ω] [TopologicalSpace C] [Fn C] [Field E] [NumberField E] [CommRing T] [TopologicalSpace T]
  {Ψ : C ≃+* ℂ} {Θ : Ω ≃+* Qb} {ι : E → T} {ε : T} {Φ : T ≃+* RamanujanSelberg.Ad E} (c : Cusps) (F : Frame ι ε Φ) (k : Dic Ψ) (Y : FiniteList (Form C ι))

def unitaryIsobaricSum₂ : RamanujanSelberg.RealIsobaricSum E := ⟨Y.n, fun j => toForm c F k.iso (Y.z j), fun _ => 0⟩
theorem exists_eq_isob_of_unitary {y : RamanujanSelberg.RealIsobaricSum E} (h : y.Unitary) : ∃ Y, y = unitaryIsobaricSum₂ c F k Y := by
  obtain ⟨r, f, x⟩ := y
  choose G hG using fun j => toForm_surj c F k.iso (f j)
  obtain rfl : _ = f := funext hG
  obtain rfl : x = fun _ => 0 := funext h
  exact ⟨⟨r, G⟩, rfl⟩
theorem rank_eq : rank Y = (unitaryIsobaricSum₂ c F k Y).rank := by
  refine Eq.trans ?_ List.sum_ofFn
  show rank Y = (List.ofFn fun j => (Y.z j).n).sum
  rw [rank]
  generalize List.ofFn _ = l
  induction l with
  | nil => rfl
  | cons x l h => exact congrArg (x + ·) h
theorem union_iff {p : ∀ f : Form C ι, (Fin f.n → C) → Prop} {p' : Form C ι → Multiset ℂ → Prop} (h : ∀ f α, p f α ↔ p' f (ms Ψ α))
    (card : ∀ f a, p' f a → a.card = f.n) (a : FiniteList C) : Union Y p a ↔ ∃ b : Fin Y.n → Multiset ℂ, (∀ j, p' (Y.z j) (b j)) ∧ lm Ψ a = ∑ j, b j := by
  have e {m : ℕ} (α : Fin m → C) (X : C) : Ψ (prod fun l => X + -α l) = ch (ms Ψ α) (Ψ X) := by
    rw [AdelicTransferComparison.prod_eq, map_prod, ch, ms, Multiset.map_map]
    exact Finset.prod_congr rfl fun l _ => by rw [← sub_eq_add_neg, map_sub]; rfl
  have f (β : ∀ j, Fin (Y.z j).n → C) : (∀ X, (prod fun j => prod fun l => X + -β j l) = a.ch X) ↔ lm Ψ a = ∑ j, ms Ψ (β j) := by
    have g (X : C) : (prod fun j => prod fun l => X + -β j l) = a.ch X ↔ ch (lm Ψ a) (Ψ X) = ch (∑ j, ms Ψ (β j)) (Ψ X) := by
      rw [← Ψ.injective.eq_iff, FiniteList.ch, e, charPolyValue_sum, AdelicTransferComparison.prod_eq, map_prod, eq_comm, Finset.prod_congr rfl fun j _ => e (β j) X]; rfl
    exact ⟨fun t => eq_of_ch_eq (Ψ.surjective.forall.2 fun X => (g X).1 (t X)), fun t X => (g X).2 (t ▸ rfl)⟩
  constructor
  · rintro ⟨β, s, t⟩
    exact ⟨_, fun j => (h _ _).1 (s j), (f β).1 t⟩
  · rintro ⟨b, s, t⟩
    choose β hβ using fun j => exists_eq_ms Ψ (card _ _ (s j))
    obtain rfl : b = fun j => ms Ψ (β j) := funext hβ
    exact ⟨β, fun j => (h _ _).2 (s j), (f β).2 t⟩
theorem sat_iff (v : RamanujanSelberg.Pl E) (a : FiniteList C) : Sat Y (placeEquiv₃ F v) a ↔ (unitaryIsobaricSum₂ c F k Y).HasIsobaricSatakeParameters v (lm Ψ a) :=
  (union_iff Y (p' := fun f => RamanujanSelberg.Sat v (toForm c F k.iso f).φ) (fun f => toForm_sat c F k.iso f v) (fun _ _ h => h.1) a).trans (by simp [RamanujanSelberg.RealIsobaricSum.HasIsobaricSatakeParameters, unitaryIsobaricSum₂]; rfl)
theorem form_inf (f : Form C ι) (τ : Emb C E) (l : Fin f.n → C) : InfinitesimalCharacterComparison.Inf ι ε Fn.i τ.1 f.φ l ↔ RamanujanSelberg.HasInfinitesimalCharacter (em Ψ E τ) (toForm c F k.iso f).φ (ms Ψ l) :=
  InfinitesimalCharacterComparison.inf_iff F k.iso k.i (fun _ => rfl) f.φ l
theorem inf_iff (τ : Emb C E) (a : FiniteList C) : Inf ε Y τ a ↔ (unitaryIsobaricSum₂ c F k Y).HasIsobaricInfinitesimalCharacter (em Ψ E τ) (lm Ψ a) :=
  (union_iff Y (p' := fun f => RamanujanSelberg.HasInfinitesimalCharacter (em Ψ E τ) (toForm c F k.iso f).φ) (fun f => form_inf c F k f τ) (fun _ _ h => InfinitesimalCharacterComparison.inf_card h) a).trans (by simp [RamanujanSelberg.RealIsobaricSum.HasIsobaricInfinitesimalCharacter, unitaryIsobaricSum₂]; rfl)
theorem ex_lm {p : FiniteList C → Prop} {p' : Multiset ℂ → Prop} (h : ∀ a, p a ↔ p' (lm Ψ a)) : (∃ a, p a) ↔ ∃ a, p' a :=
  (exists_congr h).trans (lm_surj Ψ.surjective).exists.symm
theorem forall_unitary_iff_forall_isob {p : RamanujanSelberg.RealIsobaricSum E → Prop} : (∀ y, y.Unitary → p y) ↔ ∀ Y, p (unitaryIsobaricSum₂ c F k Y) :=
  ⟨fun h _ => h _ fun _ => rfl, fun h _ u => (exists_eq_isob_of_unitary c F k u).elim fun Y e => e ▸ h Y⟩
include c F k in
theorem sep_iff : (∃ (f : Form C ι) (z : Emb C E → C), f.n = 1 ∧ InfinitesimalCharacterComparison.Unramified ε f ∧ Inj z ∧ ∀ τ, InfinitesimalCharacterComparison.Inf ι ε Fn.i τ.1 f.φ fun _ => z τ) ↔
    ∃ (f : RamanujanSelberg.Form E) (z : (E →+* ℂ) → ℂ), f.n = 1 ∧ (∀ᶠ v in cofinite, ∃ a, RamanujanSelberg.Sat v f.φ a) ∧ Function.Injective z ∧ ∀ τ, RamanujanSelberg.HasInfinitesimalCharacter τ f.φ {z τ} := by
  rw [(toForm_surj c F k.iso).exists]
  refine exists_congr fun f => ((em Ψ E).arrowCongr Ψ.toEquiv).exists_congr fun z => and_congr_right fun e => and_congr (InfinitesimalCharacterComparison.unramified_iff c F k.iso f) (and_congr ?_ ?_)
  · exact ((Ψ.toEquiv.comp_injective _).trans ((em Ψ E).symm.injective_comp z)).symm
  · refine (em Ψ E).forall_congr fun τ => (form_inf c F k f τ _).trans ?_
    simp [ms, e]

variable {k} {D : LocalLanglandsTheory.Datum} {N : Datum C Ω D.Z} (M : Match Θ k D N) {κ : E → Ω} {η : E →+* Qb} (hκ : ∀ a, Θ (κ a) = η a)
theorem rep_surj (Ψ : C ≃+* ℂ) (Z : Type) (n : ℕ) : Function.Surjective fun (ρ : Z → Mat n C) g => mm Ψ (ρ g) := (mm_surjective Ψ).comp_left
omit [Fn C] in
theorem forall_attached_iff_forall_unitary_attached {n : ℕ} {ρ : D.Z → LocalLanglandsTheory.Mat n} {p : RamanujanSelberg.RealIsobaricSum E → Prop} : (∀ y, D.Attached η ρ y → p y) ↔ ∀ y, y.Unitary → D.Attached η ρ y → p y :=
  ⟨fun h y _ => h y, fun h y a => h y a.1 a⟩
include M hκ
theorem attached_iff₂ {n : ℕ} (ρ : D.Z → Mat n C) : N.Attached ι ε κ ρ Y ↔ D.Attached η (fun g => mm Ψ (ρ g)) (unitaryIsobaricSum₂ c F k Y) :=
  (and_congr (isRep_iff M hκ ρ) (Ae_iff_eventually_cofinite F fun v => ex_lm fun a => and_congr (sat_iff c F k Y v a) (unr_iff F M hκ ρ v a))).trans (and_iff_right fun _ => rfl).symm
include c F
theorem par_iff : (∀ Y : FiniteList (Form C ι), (ForAllButFinitelyMany fun v : Place ε => ∃ a, Sat Y v a) → ∃ ρ : D.Z → Mat (rank Y) C, N.Attached ι ε κ ρ Y) ↔
    ∀ Y : RamanujanSelberg.RealIsobaricSum E, Y.Unitary → (∀ᶠ v in cofinite, ∃ a, Y.HasIsobaricSatakeParameters v a) → ∃ ρ : D.Z → LocalLanglandsTheory.Mat Y.rank, D.Attached η ρ Y := by
  rw [forall_unitary_iff_forall_isob c F k]
  refine forall_congr' fun Y => imp_congr (Ae_iff_eventually_cofinite F fun v => ex_lm (sat_iff c F k Y v)) ?_
  rw [← rank_eq, (rep_surj Ψ _ _).exists]
  exact exists_congr (attached_iff₂ c F Y M hκ)
theorem aut_iff : (∀ n (ρ : D.Z → Mat n C), N.IsRep κ ρ → ∃ Y, N.Attached ι ε κ ρ Y) ↔ ∀ n (ρ : D.Z → LocalLanglandsTheory.Mat n), D.IsRep η ρ → ∃ Y, D.Attached η ρ Y := by
  simp only [(rep_surj Ψ _ _).forall]
  refine forall₂_congr fun n ρ => imp_congr (isRep_iff M hκ ρ) ⟨fun ⟨Y, h⟩ => ⟨_, (attached_iff₂ c F Y M hκ ρ).1 h⟩, fun ⟨y, h⟩ => ?_⟩
  obtain ⟨Y, rfl⟩ := exists_eq_isob_of_unitary c F k h.1
  exact ⟨Y, (attached_iff₂ c F Y M hκ ρ).2 h⟩
omit c in
theorem unique_iff : (∀ n n' (ρ : D.Z → Mat n C) (ρ' : D.Z → Mat n' C), N.IsRep κ ρ → N.IsRep κ ρ' → (ForAllButFinitelyMany fun v : Place ε => ∃ a, N.Unr ι κ ρ v a ∧ N.Unr ι κ ρ' v a) →
    ∀ g, N.H κ g → tr (ρ g) = tr (ρ' g)) ↔ ∀ n n' (ρ : D.Z → LocalLanglandsTheory.Mat n) (ρ' : D.Z → LocalLanglandsTheory.Mat n'), D.IsRep η ρ → D.IsRep η ρ' →
    (∀ᶠ v in cofinite, ∃ a, D.Unr η ρ v a ∧ D.Unr η ρ' v a) → ∀ g, D.H η g → (ρ g).trace = (ρ' g).trace := by
  simp only [(rep_surj Ψ _ _).forall, isRep_iff M hκ, h_iff M hκ, ← Ψ.injective.eq_iff, map_tr]
  exact forall₄_congr fun _ _ ρ ρ' => forall₂_congr fun _ _ => imp_congr_left (Ae_iff_eventually_cofinite F fun v => ex_lm fun a => and_congr (unr_iff F M hκ ρ v a) (unr_iff F M hκ ρ' v a))
theorem good_iff : (∀ n (ρ : D.Z → Mat n C) Y, N.Attached ι ε κ ρ Y → ∀ (v : Place ε) a, Sat Y v a → N.Unr ι κ ρ v a) ↔
    ∀ n (ρ : D.Z → LocalLanglandsTheory.Mat n) Y, D.Attached η ρ Y → ∀ v a, Y.HasIsobaricSatakeParameters v a → D.Unr η ρ v a := by
  simp only [(rep_surj Ψ _ _).forall]
  refine forall₂_congr fun n ρ => ?_
  rw [forall_attached_iff_forall_unitary_attached, forall_unitary_iff_forall_isob c F k]
  simp only [attached_iff₂ c F _ M hκ, (placeEquiv₃ F).surjective.forall, (lm_surj Ψ.surjective).forall, sat_iff c F k, unr_iff F M hκ]
theorem arch_iff (ex : ∀ x, Ψ (Fn.exp x) = Complex.exp (Ψ x)) : (∀ n (ρ : D.Z → Mat n C) Y (l : Emb C E → FiniteList C), N.Attached ι ε κ ρ Y → (∀ τ, Inf ε Y τ (l τ)) →
    ∀ x (τ : Emb C E) (u : Star C) ζ, (∀ a, τ.1 a = N.e.1 (N.gal x (κ a))) → u.1 = Fn.exp ζ →
      tr (ρ (x⁻¹ * N.ι u * x)) = sm fun j => Fn.exp ((l τ).z j * ζ + -(cj ((l τ).z j) * cj ζ))) ↔
    ∀ n (ρ : D.Z → LocalLanglandsTheory.Mat n) Y (l : (E →+* ℂ) → Multiset ℂ), D.Attached η ρ Y → (∀ τ, Y.HasIsobaricInfinitesimalCharacter τ (l τ)) → ∀ x (u : ℂˣ) ζ, (u : ℂ) = Complex.exp ζ →
      (ρ (x⁻¹ * D.ι u * x)).trace = ((l (D.emb η x)).map fun z => Complex.exp (z * ζ - conj z * conj ζ)).sum := by
  have s : Function.Surjective fun (l : Emb C E → FiniteList C) t => lm Ψ (l ((em Ψ E).symm t)) :=
    (lm_surj Ψ.surjective).comp_left.comp ((em Ψ E).arrowCongr (.refl _)).surjective
  have e (x) (τ : Emb C E) : (∀ a, τ.1 a = N.e.1 (N.gal x (κ a))) ↔ τ = (em Ψ E).symm (D.emb η x) := by
    rw [Equiv.eq_symm_apply, RingHom.ext_iff]
    exact forall_congr' fun a => by rw [← Ψ.injective.eq_iff, M.e, M.gal, hκ]; rfl
  simp only [(rep_surj Ψ _ _).forall, s.forall, e]
  refine forall₂_congr fun n ρ => ?_
  rw [forall_comm, forall_comm (α := RamanujanSelberg.RealIsobaricSum E)]
  refine forall_congr' fun l => ?_
  rw [forall_attached_iff_forall_unitary_attached, forall_unitary_iff_forall_isob c F k]
  simp only [attached_iff₂ c F _ M hκ, (em Ψ E).surjective.forall, inf_iff c F k, Equiv.symm_apply_apply, (st k.iso).surjective.forall, Ψ.surjective.forall,
    ← Ψ.injective.eq_iff, map_tr, map_finiteSum, ex, lm_sum, map_add, map_neg, map_mul Ψ, k.cj, st_val, M.ι, sub_eq_add_neg]
  exact forall₄_congr fun _ _ _ _ => ⟨fun h u ζ => h _ u ζ rfl, fun h _ u ζ t => t ▸ h u ζ⟩
theorem artin_iff : (∀ n (ρ : D.Z → Mat n C) Y, N.Attached ι ε κ ρ Y → Y.n = 1 → (∀ τ, Inf ε Y τ ⟨n, fun _ => 0⟩) →
    ∃ A : FiniteList Ω, ∀ g, N.H κ g → (∀ j, N.gal g (A.z j) = A.z j) → ρ g = diagonalMatrix fun _ => 1) ↔ ∀ n (ρ : D.Z → LocalLanglandsTheory.Mat n) Y, D.Attached η ρ Y → Y.r = 1 →
    (∀ τ, Y.HasIsobaricInfinitesimalCharacter τ (Multiset.replicate n 0)) → ∃ A : Finset Qb, ∀ g, D.H η g → (∀ a ∈ A, D.gal g a = a) → ρ g = 1 := by
  simp only [(rep_surj Ψ _ _).forall]
  refine forall₂_congr fun n ρ => ?_
  have e : lm Ψ ⟨n, fun _ => 0⟩ = Multiset.replicate n 0 := by simp [lm]
  rw [forall_attached_iff_forall_unitary_attached, forall_unitary_iff_forall_isob c F k]
  simp only [attached_iff₂ c F _ M hκ, (em Ψ E).surjective.forall, inf_iff c F k, e, ex_fix M.gal, h_iff M hκ, ← (mm_injective Ψ).eq_iff, matrixMap_one]
  rfl

end GeneralLinearForms.CompletedLFunctionComparison
