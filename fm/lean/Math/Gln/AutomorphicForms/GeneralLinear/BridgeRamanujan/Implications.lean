import Gln.AutomorphicForms.GeneralLinear.BridgeRamanujan.Lemmas

open NumberField IsDedekindDomain Filter Topology RamanujanSelberg RamanujanBound.Statement
open scoped Classical

noncomputable section
namespace GeneralLinearForms.RamanujanBridge

theorem ofClaim (cx : ComplexNumbersModel) (ad : St_ad) (pl : PlaceIdempotentCharacterisation) (sat : St_sat) (cu2 : CuspidalityAveragesOfIntegral) (H : Claim) (n : ℕ) : Ramanujan n := by
  intro E _ _ v φ α h1 h2 i
  obtain ⟨ψ, rfl⟩ : ∃ ψ : Mat n (Ad E) → ℂ, φ = fun g : G E n => ψ g.val :=
    ⟨fun m => if h : IsUnit (Matrix.of m) then φ h.unit else 0, funext fun g => ((dif_pos g.isUnit).trans (congrArg φ (IsUnit.unit_of_val_units _))).symm⟩
  obtain ⟨d, b, hb⟩ := (ad E).1
  have s := (cx.2.2 v.asIdeal.absNorm _).2 rfl
  obtain ⟨p, r⟩ := H n E (Ad E) ℂ d b _ _ _ _ _ _ ψ α ((ad E).2 d b hb) cx.1 ((pl E _ _).2 ⟨v, rfl, rfl⟩) s.1 s.2 (cu2 E n ψ h1) ((sat E n v ψ α).2 h2) i
  rw [cx.2.1, not_lt] at p
  have := r _ (mul_inv_cancel₀ (norm_pos_iff.1 (one_pos.trans_le p)))
  rw [cx.2.1, not_lt, norm_inv] at this
  exact le_antisymm ((one_le_inv₀ (one_pos.trans_le p)).1 this) p

theorem toClaim' (cx : ComplexNumbersModel) (cxU : ComplexNumbersUnique) (adU : AdelesUnique) (tr : St_tr) (pl : PlaceIdempotentCharacterisation) (sat : St_sat) (cu1 : CuspidalityIntegralOfAverages) (H : ∀ n, Ramanujan n)
    {n : ℕ} {E T C : Type} [Field E] [CommRing T] [CommRing C] [TopologicalSpace T] [TopologicalSpace C] {d : ℕ} {b : Fin d → E} {ι : E → T} {ε e : T} {q : ℕ}
    {c : Fin 2 → C} {s : C} {φ : Mat n T → C} {α : Fin n → C} (hA : IsAdeles b ι ε) (hC : IsComplex c) (hP : IsPlace e ε q) (s1 : s * s = nat q)
    (s2 : s ∈ closure {x | ∃ M m, nat (M + 1) * x = nat m}) (h1 : IsCusp ι φ) (h2 : IsSat e s φ α) (i : Fin n) : ¬ Small (α i) ∧ ∀ β, α i * β = 1 → ¬ Small β := by
  obtain ⟨_, Φ, hΦ, e1, e2⟩ := adU E T d b ι ε hA
  obtain ⟨Ψ, hΨ⟩ := cxU C c hC
  obtain ⟨t0, t1, t2, t3⟩ := tr n E T _ C _ Φ Ψ e φ hΦ hΨ
  obtain ⟨v, e3, rfl⟩ := (pl E _ _).1 (e2 ▸ t1 ε q hP)
  have e4 : Ψ s = _ := (cx.2.2 v.asIdeal.absNorm _).1 ⟨by rw [← map_mul, s1, nat_eq, nat_eq, map_natCast],
    map_mem_closure hΨ.1 s2 fun x ⟨M, m, h⟩ => ⟨M, m, by simpa using congrArg Ψ h⟩⟩
  have a1 := t2 ι h1
  have a2 := t3 s α h2
  rw [funext e1] at a1
  rw [e3, e4] at a2
  have h := H n E v _ _ (cu1 E n _ a1) ((sat E n v _ _).1 a2) i
  refine ⟨fun k => ((cx.2.1 _).1 ((t0 _).2 k)).ne h, fun β k k' => ((cx.2.1 _).1 ((t0 _).2 k')).ne ?_⟩
  simpa [h] using congrArg (fun x => ‖Ψ x‖) k

theorem toClaim (cx : ComplexNumbersModel) (cxU : ComplexNumbersUnique) (adU : AdelesUnique) (tr : St_tr) (pl : PlaceIdempotentCharacterisation) (sat : St_sat) (cu1 : CuspidalityIntegralOfAverages) (H : ∀ n, Ramanujan n) : Claim := by
  intro n E T C _ _ _ _ _ d b ι ε e q c s φ α hA hC
  let _ := hA.ring.toCommRing
  let F : Field E := IsField.toField ⟨⟨1, 0, hA.ne⟩, hA.ring.mul_comm, fun h => hA.inv _ h⟩
  exact @toClaim' cx cxU adU tr pl sat cu1 H n E T C F hA.toIsRing.toCommRing hC.toIsRing.toCommRing _ _ d b ι ε e q c s φ α hA hC

end GeneralLinearForms.RamanujanBridge
