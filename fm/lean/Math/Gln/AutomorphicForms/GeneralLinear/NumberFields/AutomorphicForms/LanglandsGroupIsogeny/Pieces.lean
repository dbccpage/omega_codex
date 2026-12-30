import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupIsogeny.CharacterStabiliserLemmas

open Filter Topology Function
open ModelCorollaries.Statement (Rep)
open Subgroup (zpowers)

noncomputable section
namespace GeneralLinearForms.Unique
open FullP CosetP CharacterStabilisers
open scoped Pointwise

theorem PieceP.mem_sup {G : Type} [Group G] {N : Subgroup G} {u p : G} (n : u ∈ Subgroup.normalizer (N : Set G)) (m : p ∈ zpowers u ⊔ N) :
    ∃ k : ℤ, p * u ^ k ∈ N := by
  rw [sup_comm, ← SetLike.mem_coe, Subgroup.coe_mul_of_right_le_normalizer_left _ _ (Subgroup.zpowers_le.2 n)] at m
  obtain ⟨a, ha, _, ⟨k, rfl⟩, rfl⟩ := m
  exact ⟨-k, by simpa using ha⟩

theorem s_piece (h46 : St_s) : St_piece := by
  intro G G' Γ _ γ γ' S hS Φ al Q A _ Y U θ up st ⟨U₀, u, o, nu, eU, pc⟩
  have h := al.1
  obtain ⟨-, -, AZ, ΦQ, AQ, onto, sg⟩ := id up
  obtain ⟨cj, ex⟩ := (h46 G G' Γ γ γ' S hS Φ al).2 Q A up
  have AU : A ≤ U₀ := fun a m => G0_le o (AZ m).1
  have UU : U₀ ≤ U := eU ▸ le_sup_right
  obtain ⟨σ, σQ, σs, σn, eσ⟩ : ∃ σ ∈ Q, Sig S Φ σ ∧ σ.1 ∈ Subgroup.normalizer (U₀ : Set G) ∧ U ≤ zpowers σ.1 ⊔ U₀ := by
    obtain ⟨u', m⟩ := onto u
    obtain ⟨a, ha, s⟩ := sg _ m
    refine ⟨_, mul_mem (AQ a ha) m, s, mul_mem (Subgroup.le_normalizer (AU ha)) (norm_iff.1 nu), eU.le.trans (sup_le (Subgroup.zpowers_le.2 ?_) le_sup_right)⟩
    exact (mul_mem_cancel_left (Subgroup.mem_sup_right (AU ha))).1 (Subgroup.mem_sup_left (Subgroup.mem_zpowers (a * u)))
  let N := Subgroup.closure {τ | τ ∈ Q ∧ τ.1 ∈ U₀ ∧ Sig S Φ τ}
  have n1 (q) (m : q ∈ Q) (n : q.1 ∈ Subgroup.normalizer (U₀ : Set G)) : N ≤ N.comap (MulAut.conj q).toMonoidHom :=
    (Subgroup.closure_le _).2 fun τ t => Subgroup.subset_closure
      ⟨mul_mem (mul_mem m t.1) (inv_mem m), (Subgroup.mem_normalizer_iff.1 n _).1 t.2.1, cj _ _ m t.2.2⟩
  have nN : σ ∈ Subgroup.normalizer (N : Set (G × G')) := Subgroup.mem_normalizer_iff.2 fun x =>
    ⟨fun m => n1 σ σQ σn m, fun m => by simpa [mul_assoc] using n1 _ (inv_mem σQ) (inv_mem σn) m⟩
  let M := zpowers σ ⊔ N
  have key (y) (hy : y ∈ Y) (H) (l : U₀ ≤ H) (l' : H ≤ U) (f : H ≤ fix (θ y)) (a : A) (p) (pQ : p ∈ Q) (pH : p.1 ∈ H) (ps : Sig S Φ p)
      (m : (a.1, 1)⁻¹ * p ∈ M) : θ y a = 1 := by
    obtain ⟨s, hs⟩ := ex H _ (Subgroup.isOpen_mono l o) ((pc y hy).2.2.2.2 H l l' f)
    let L := s.ker.map (Subgroup.subtype _)
    have sL (q) (m : q ∈ Q) (n : q.1 ∈ H) (t : Sig S Φ q) : q ∈ L := ⟨⟨q, m, n, trivial⟩, (hs _).2 t, rfl⟩
    have NL : N ≤ L := (Subgroup.closure_le _).2 fun τ t => sL τ t.1 (l t.2.1) t.2.2
    obtain ⟨k, hk⟩ := PieceP.mem_sup nN m
    have kH : (σ ^ k).1 ∈ H := (mul_mem_cancel_left (mul_mem (inv_mem (l (AU a.2))) pH)).1 (Subgroup.map_subtype_le _ (NL hk)).2.1
    obtain ⟨q, hq, e⟩ := inv_mem_iff.1 ((mul_mem_cancel_right (sL p pQ pH ps)).1 ((mul_mem_cancel_right
      (sL _ (zpow_mem σQ k) kH (sig_mem hS h σs (Subgroup.mem_sup_left ⟨k, rfl⟩)))).1 (NL hk)))
    exact ((hs q).1 a e).symm.trans hq
  have key' (y) (hy : y ∈ Y) (a b : A) (p) (m : (a.1, 1)⁻¹ * p ∈ M) (n : (b.1, 1)⁻¹ * p ∈ M) : θ y a = θ y b := by
    rw [← inv_mul_eq_one, ← map_inv, ← map_mul]
    refine key y hy U₀ le_rfl UU (pc y hy).2.2.2.1 _ 1 (one_mem _) (one_mem _) (sig_Φ hS h (one_mem _)) ?_
    convert mul_mem n (inv_mem m) using 1
    ext <;> simp [mul_assoc]
  have dec (p : G × G') : ∃ a : A, p ∈ Q → p.1 ∈ U → (a.1, 1)⁻¹ * p ∈ M := by
    by_cases m : p ∈ Q ∧ p.1 ∈ U
    · obtain ⟨k, hk⟩ := PieceP.mem_sup σn (eσ m.2)
      have qQ := mul_mem m.1 (zpow_mem σQ k)
      obtain ⟨a, ha, s⟩ := sg _ qQ
      have : (a, 1) * (p * σ ^ k) ∈ M := Subgroup.mem_sup_right (Subgroup.subset_closure ⟨mul_mem (AQ a ha) qQ, mul_mem (AU ha) hk, s⟩)
      rw [← mul_assoc, mul_mem_cancel_right (Subgroup.mem_sup_left (Subgroup.zpow_mem_zpowers σ k))] at this
      exact ⟨⟨a, ha⟩⁻¹, fun _ _ => by simpa using this⟩
    · exact ⟨1, fun a b => (m ⟨a, b⟩).elim⟩
  choose α hα using dec
  refine ⟨fun p y => θ y (α p), fun p pQ pU y hy => ⟨fun y' hy' => by simp only [(pc y hy).2.1 y' hy', MonoidHom.mul_apply], fun q qQ qU => ?_, fun a e => ?_, fun s f => ?_⟩⟩
  · simp only [(pc y hy).2.2.1 _ (inv_mem pU), act_apply]
    rw [mul_comm, ← map_mul]
    refine key' y hy _ _ _ (hα _ (mul_mem pQ qQ) (mul_mem pU qU)) ?_
    convert mul_mem (hα p pQ pU) (hα q qQ qU) using 1
    ext <;> simp [mul_assoc]
  · exact key' y hy _ _ _ (hα p pQ pU) (by rw [e, inv_mul_cancel]; exact one_mem _)
  · refine key y hy (zpowers p.1 ⊔ U₀) le_sup_right (sup_le (Subgroup.zpowers_le.2 pU) UU) (sup_le (Subgroup.zpowers_le.2 ?_) (pc y hy).2.2.2.1) _ p pQ
      (Subgroup.mem_sup_left (Subgroup.mem_zpowers _)) s (hα p pQ pU)
    exact ((pc y hy).2.2.1 _ pU).symm.trans (congrArg θ f)

end GeneralLinearForms.Unique
