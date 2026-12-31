import Gln.AutomorphicForms.GeneralLinear.ProductsFromTransfers.IsobaricSums

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.IsobaricTwist
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.FieldsBelow GeneralLinearForms.IsobaricUniqueness GeneralLinearForms.WhittakerExponentBound GeneralLinearForms.ProductsFromTransfers

variable {k : Type} [Field k] [NumberField k]

def F (S : Finset (Pl k)) (e : Pl k → ℂ) (x : ℝ × Sys k) : ℝ × Sys k := (x.1, fun v => if v ∈ S then 0 else tw x.2 e v)

theorem ev_F (S : Finset (Pl k)) (e : Pl k → ℂ) (m : Multiset (ℝ × Sys k)) (v : Pl k) (hv : v ∉ S) :
    ev (m.map (F S e)) v = tw (ev m) e v := by
  simp only [ev, tw, Multiset.bind_map, Multiset.map_bind, F, if_neg hv, Multiset.map_map, Function.comp_def]
  refine Multiset.bind_congr fun x _ => Multiset.map_congr rfl fun z _ => ?_
  ring

theorem sum_F (A : satakeSystemTheory.CuspClosureRules k) (S : Finset (Pl k)) (e : Pl k → ℂ) (he : satakeSystemTheory.Cusp S (ch e)) (m : Multiset (ℝ × Sys k))
    (hm : IsSum satakeSystemTheory S m) : IsSum satakeSystemTheory S (m.map (F S e)) := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hy
  refine ⟨A.congr S (tw x.2 e) _ (fun v hv => ?_) (A.tw S _ _ (hm x hx).1 he), fun v hv => ?_⟩
  · simp [F, hv]
  · simp [F, hv]

theorem F_F (S : Finset (Pl k)) (e e' : Pl k → ℂ) (h : ∀ v ∉ S, e v * e' v = 1) (x : ℝ × Sys k) (hx : ∀ v ∈ S, x.2 v = 0) :
    F S e' (F S e x) = x := by
  refine Prod.ext rfl (funext fun v => ?_)
  by_cases hv : v ∈ S
  · simp [F, hv, hx v hv]
  · simp only [F, if_neg hv, tw, Multiset.map_map, Function.comp_def, mul_assoc, h v hv, mul_one, Multiset.map_id']

theorem main : RankinSelbergIntegrals.St_ok0 → St_aT := by
  intro ok k _ _ S e he
  have A := ok.api k
  have h0 : ∀ v ∉ S, e v ≠ 0 := fun v hv => (A.nrm S _ he v hv).2 (e v) (by simp [ch])
  have he' : satakeSystemTheory.Cusp S (ch fun v => (e v)⁻¹) := by
    refine A.congr S _ _ (fun v hv => ?_) (A.cj S _ he)
    have := (A.uni S _ he v hv).1
    simpa [ch, SatakeSystemBackground.cj] using this.symm
  have s1 : ∀ (e : Pl k → ℂ), satakeSystemTheory.Cusp S (ch e) → ∀ x : ShiftedCuspidalTerm S, IsSum satakeSystemTheory S {F S e x.1} := fun e he x => by
    simpa using sum_F A S e he _ x.2
  have z : ∀ x : ShiftedCuspidalTerm S, ∀ v ∈ S, x.1.2 v = 0 := fun x => (x.2 x.1 (by simp)).2
  refine ⟨h0, ?_, ⟨fun x => ⟨F S e x.1, s1 e he x⟩, fun x => ⟨F S _ x.1, s1 _ he' x⟩, fun x => Subtype.ext ?_, fun x => Subtype.ext ?_⟩, fun x => ⟨rfl, fun v hv => ?_, fun p hp => ?_⟩⟩
  · rintro γ ⟨m, hm, h⟩
    refine ⟨_, sum_F A S e he m hm, fun v hv => ?_⟩
    rw [ev_F S e m v hv]; simp only [tw, h v hv]
  · exact F_F S e _ (fun v hv => mul_inv_cancel₀ (h0 v hv)) _ (z x)
  · exact F_F S _ e (fun v hv => inv_mul_cancel₀ (h0 v hv)) _ (z x)
  · simp [F, hv]
  · have := ev_F S e {x.1} p.1 hp
    rw [Multiset.map_singleton] at this
    show ps 1 (ev {F S e x.1}) p = _ * ps 1 (ev {x.1}) p
    simp only [ps, this, tw, Multiset.map_map, Function.comp_def, mul_pow, one_mul]
    rw [← Multiset.sum_map_mul_left]
    exact congrArg _ (Multiset.map_congr rfl fun z _ => mul_comm _ _)

end GeneralLinearForms.Proofs₂.IsobaricTwist
