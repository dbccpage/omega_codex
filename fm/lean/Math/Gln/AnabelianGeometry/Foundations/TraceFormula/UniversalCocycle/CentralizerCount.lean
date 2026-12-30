import Gln.AnabelianGeometry.Foundations.TraceFormula.UniversalCocycle.Statements

noncomputable section
namespace PadicSections
namespace G
namespace SemidirectCentralizerCount

open PadicSections.G.SemidirectIntRepresentation PadicSections.G.ConjugationTraceFormula

variable {Q : Type} [Group Q] (a : Q ≃* Q)

lemma sig_mul_inl (q : Q) : sSig Q a * SemidirectProduct.inl q =
    (⟨a q, Multiplicative.ofAdd 1⟩ : SG Q a) := by
  ext <;> simp [sSig, sAct_apply]

lemma inl_mul_g (t q : Q) : (SemidirectProduct.inl t : SG Q a) * ⟨a q, Multiplicative.ofAdd 1⟩ =
    ⟨t * a q, Multiplicative.ofAdd 1⟩ := by
  ext <;> simp

lemma g_mul_inl (t q : Q) : (⟨a q, Multiplicative.ofAdd 1⟩ : SG Q a) * SemidirectProduct.inl t =
    ⟨a q * a t, Multiplicative.ofAdd 1⟩ := by
  ext <;> simp [sAct_apply]

lemma sig_mul_inl' (t : Q) : sSig Q a * SemidirectProduct.inl t =
    (⟨a t, Multiplicative.ofAdd 1⟩ : SG Q a) := sig_mul_inl a t

lemma conj_iff (t q : Q) :
    (SemidirectProduct.inl t : SG Q a) * (sSig Q a * SemidirectProduct.inl q) *
      (SemidirectProduct.inl t : SG Q a)⁻¹ = sSig Q a ↔ t * a q = a t := by
  rw [mul_inv_eq_iff_eq_mul, sig_mul_inl, inl_mul_g, sig_mul_inl']
  simp [SemidirectProduct.ext_iff]

lemma comm_iff (t q : Q) :
    (SemidirectProduct.inl t : SG Q a) ∈ Subgroup.centralizer {sSig Q a * SemidirectProduct.inl q} ↔
      t * a q = a q * a t := by
  rw [Subgroup.mem_centralizer_singleton_iff, sig_mul_inl, inl_mul_g, g_mul_inl]
  simp [SemidirectProduct.ext_iff]

lemma fix_iff (q c : Q) : a (q * c) = c ↔ c⁻¹ * a q = a c⁻¹ := by
  rw [map_mul, map_inv]
  constructor
  · intro h
    calc c⁻¹ * a q = (a q * a c)⁻¹ * a q := by rw [h]
      _ = (a c)⁻¹ := by group
  · intro h
    calc a q * a c = c * (c⁻¹ * a q) * a c := by group
      _ = c * (a c)⁻¹ * a c := by rw [h]
      _ = c := by group

lemma shift_iff (q t0 s : Q) (h0 : t0 * a q = a t0) :
    s * a q = a q * a s ↔ (t0 * s) * a q = a (t0 * s) := by
  have hq : a q = t0⁻¹ * a t0 := by rw [← h0]; group
  rw [map_mul, hq]
  constructor
  · intro h
    calc t0 * s * (t0⁻¹ * a t0) = t0 * (s * (t0⁻¹ * a t0)) := by group
      _ = t0 * (t0⁻¹ * a t0 * a s) := by rw [h]
      _ = a t0 * a s := by group
  · intro h
    calc s * (t0⁻¹ * a t0) = t0⁻¹ * (t0 * s * (t0⁻¹ * a t0)) := by group
      _ = t0⁻¹ * (a t0 * a s) := by rw [h]
      _ = t0⁻¹ * a t0 * a s := by group

open Classical in
lemma card_fix (q : Q) : Nat.card {c : Q // a (q * c) = c} =
    if (∃ t : Q, t * a q = a t) then Nat.card {s : Q // s * a q = a q * a s} else 0 := by
  have e1 : {c : Q // a (q * c) = c} ≃ {t : Q // t * a q = a t} :=
    Equiv.subtypeEquiv (Equiv.inv Q) (fun c => fix_iff a q c)
  split_ifs with h
  · obtain ⟨t0, h0⟩ := h
    have e2 : {s : Q // s * a q = a q * a s} ≃ {t : Q // t * a q = a t} :=
      Equiv.subtypeEquiv (Equiv.mulLeft t0) (fun s => shift_iff a q t0 s h0)
    exact Nat.card_congr (e1.trans e2.symm)
  · rw [Nat.card_congr e1]
    exact Nat.card_eq_zero.mpr (Or.inl ⟨fun x => h ⟨x.1, x.2⟩⟩)

lemma card_cent_semidirectProduct_eq (q : Q) : Nat.card (centralizerIn₂ (sGam Q a) (sSig Q a * SemidirectProduct.inl q)) =
    Nat.card {s : Q // s * a q = a q * a s} := by
  symm
  refine Nat.card_eq_of_bijective
    (fun s => ⟨SemidirectProduct.inl s.1, Subgroup.mem_inf.mpr ⟨⟨s.1, rfl⟩, (comm_iff a s.1 q).mpr s.2⟩⟩)
    ⟨?_, ?_⟩
  · intro s s' h
    apply Subtype.ext
    have := congrArg (fun x => (x.1 : SG Q a)) h
    exact SemidirectProduct.inl_injective this
  · rintro ⟨x, hx⟩
    obtain ⟨⟨s, rfl⟩, hc⟩ := Subgroup.mem_inf.mp hx
    exact ⟨⟨s, (comm_iff a s q).mp hc⟩, rfl⟩

lemma exists_iff (q : Q) : (∃ δ : sGam Q a, (δ : SG Q a) * (sSig Q a * SemidirectProduct.inl q) *
    (δ : SG Q a)⁻¹ = sSig Q a) ↔ ∃ t : Q, t * a q = a t := by
  constructor
  · rintro ⟨⟨_, ⟨t, rfl⟩⟩, h⟩
    exact ⟨t, (conj_iff a t q).mp h⟩
  · rintro ⟨t, h⟩
    exact ⟨⟨_, ⟨t, rfl⟩⟩, (conj_iff a t q).mpr h⟩

end SemidirectCentralizerCount
end G
end PadicSections
