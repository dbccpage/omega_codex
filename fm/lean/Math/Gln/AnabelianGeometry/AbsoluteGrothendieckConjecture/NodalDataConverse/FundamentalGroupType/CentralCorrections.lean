import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataConverse.FundamentalGroupType.HomomorphismsOnGenerators

namespace AbsoluteGrothendieck.NodalDataConverse
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MarkedGraphOfGroups
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem prod_ofFn_mul_central {P A : Type} [Group P] [AddCommGroup A] (ι : A → P) (hι : ∀ x z, ι (x + z) = ι x * ι z)
    (hc : ∀ x g, g * ι x = ι x * g) : ∀ {m : ℕ} (ξ : Fin m → P) (l : Fin m → A),
    (List.ofFn fun j => ξ j * ι (l j)).prod = (List.ofFn ξ).prod * ι (∑ j, l j) := by
  have h0 : ι 0 = 1 := by
    have := hι 0 0
    rw [add_zero] at this
    exact (mul_eq_left.1 this.symm)
  intro m
  induction m with
  | zero => intro ξ l; simp [h0]
  | succ m ih =>
    intro ξ l
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons, ih, Fin.sum_univ_succ, hι]
    simp only [mul_assoc]
    rw [← mul_assoc (ι (l 0)), ← hc, mul_assoc]

variable {k n : ℕ} {S : NodalGraphShape k n} {D : Fin (S.r + 1) → Type} [∀ v : Fin (S.r + 1), Group (D v)]
  [∀ v : Fin (S.r + 1), TopologicalSpace (D v)] [∀ v : Fin (S.r + 1), IsTopologicalGroup (D v)]
  {F : Type} [Group F] [TopologicalSpace F] {y : ∀ v : Fin (S.r + 1), S.Fa v → D v}
  {α β : ∀ v : Fin (S.r + 1), Fin (S.gv v) → D v} {i : ∀ v : Fin (S.r + 1), D v →* F} {t : Fin k → F}

theorem sum_vertices_flags_eq_edges_add_legs {A : Type} [AddCommMonoid A] (f : GraphFlag k n → A) :
    ∑ v : Fin (S.r + 1), ∑ j : Fin (S.nv v), f (S.ev v j).1 =
      ∑ e : Fin k, (f (Sum.inl (e, false)) + f (Sum.inl (e, true))) + ∑ j : Fin n, f (Sum.inr j) := by
  have h1 : ∀ v, ∑ j : Fin (S.nv v), f (S.ev v j).1 = ∑ b : S.Fa v, f b.1 := fun v =>
    Equiv.sum_comp (S.ev v) fun b => f b.1
  simp only [h1]
  rw [Fintype.sum_fiberwise S.vx f, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, add_comm]

theorem sum_flags_single_eq_single_vertex {A : Type} [AddCommMonoid A] (c : GraphFlag k n) (x : A) (v : Fin (S.r + 1)) :
    ∑ j : Fin (S.nv v), (Pi.single c x : GraphFlag k n → A) (S.ev v j).1 =
      (Pi.single (S.vx c) x : Fin (S.r + 1) → A) v := by
  rw [Equiv.sum_comp (S.ev v) fun b => (Pi.single c x : GraphFlag k n → A) b.1]
  by_cases h : S.vx c = v
  · rw [Finset.sum_eq_single ⟨c, h⟩ (fun b _ hb => Pi.single_eq_of_ne (fun e => hb (Subtype.ext e)) _)
      (fun h => absurd (Finset.mem_univ _) h)]
    subst h
    simp
  · rw [Pi.single_eq_of_ne (Ne.symm h)]
    exact Finset.sum_eq_zero fun b _ => Pi.single_eq_of_ne (fun e : b.1 = c => h (by rw [← e]; exact b.2)) _

theorem exists_hom_of_central_corrections (hF : Flow_Cut) (hS : S.IsStableConnectedWithLeg) (hV : ProPVertexGroupsMarked p y α β) (hU : IsProPFundamentalGroup p y i t) {P Q A : Type} [Group P] [Finite P]
    [Group Q] [Finite Q] [AddCommGroup A] (hp : IsPGroup p P) (hq : IsPGroup p Q) (π : P →* Q) (ι : A → P)
    (hι : ∀ x z, ι (x + z) = ι x * ι z) (hc : ∀ x g, g * ι x = ι x * g) (hπ : ∀ x, π (ι x) = 1)
    (κ : F →* Q) (hκ : IsLocallyConstant κ)
    (a b : ∀ v : Fin (S.r + 1), Fin (S.gv v) → P) (ξ : GraphFlag k n → P) (s : Fin k → P)
    (ρ : Fin (S.r + 1) → A) (c : Fin k → A) (l : Fin n → A)
    (k1 : ∀ v j, π (a v j) = κ (i v (α v j))) (k2 : ∀ v j, π (b v j) = κ (i v (β v j)))
    (k3 : ∀ c, π (ξ c) = κ (flagGroupGenerator y i c)) (k4 : ∀ e, π (s e) = κ (t e))
    (h1 : ∀ v, rel (a v) (b v) (fun j => ξ (S.ev v j).1) * ι (ρ v) = 1)
    (h2 : ∀ e, s e * ξ (Sum.inl (e, false)) * (s e)⁻¹ * ξ (Sum.inl (e, true)) * ι (c e) = 1)
    (h3 : ∑ v, ρ v = ∑ e, c e + ∑ j, l j) :
    ∃ ψ : F →* P, IsLocallyConstant ψ ∧ (∀ f, π (ψ f) = κ f) ∧
      ∀ j, ∃ q : P, ψ (flagGroupGenerator y i (Sum.inr j)) = q * (ξ (Sum.inr j) * ι (l j)) * q⁻¹ := by
  obtain ⟨lam, l1, l2, l3⟩ := hF k n S A ρ c l hS h3
  obtain ⟨ψ, q, a1, a2, a3, a4, a5, a6⟩ := exists_hom_of_values_on_generators hV hU hp a b (fun c => ξ c * ι (lam c)) s
    (fun v => by
      rw [← h1 v, ← l1]
      unfold rel
      rw [prod_ofFn_mul_central ι hι hc, mul_assoc])
    (fun e => by
      rw [← h2 e, ← l2, hι]
      simp only [mul_assoc]
      rw [← mul_assoc (ι _) (s e)⁻¹, ← hc, mul_assoc, ← mul_assoc (ι _) (ξ _), ← hc, mul_assoc])
  have := hom_eq_and_conjugator_eq_one_of_generators hV hU hq (π.comp ψ) κ (fun v => π (q v)) (a1.comp π) hκ (by simp only [a2, map_one])
    (fun v j => by simp only [MonoidHom.comp_apply, a3, map_mul, map_inv, k1])
    (fun v j => by simp only [MonoidHom.comp_apply, a4, map_mul, map_inv, k2])
    (fun c => by simp only [MonoidHom.comp_apply, a5, map_mul, map_inv, k3, hπ, mul_one])
    (fun e => by simp only [MonoidHom.comp_apply, a6, map_mul, map_inv, k4])
  exact ⟨ψ, a1, DFunLike.congr_fun this.1, fun j => ⟨_, by rw [a5, l3]⟩⟩

theorem surfaceRelation_comm_eq_prod {M : Type} [CommGroup M] {g m : ℕ} (a b : Fin g → M) (ξ : Fin m → M) : rel a b ξ = ∏ j, ξ j := by
  unfold rel
  rw [List.prod_ofFn, List.prod_ofFn]
  simp

theorem sum_character_flagGroupGenerator_eq_zero (hV : ProPVertexGroupsMarked p y α β) {A : Type} [AddCommGroup A] (ψ : F →* Multiplicative A) (v : Fin (S.r + 1)) :
    ∑ j, (ψ (flagGroupGenerator y i (S.ev v j).1)).toAdd = 0 := by
  have h := vertex_relation_map_eq_one (i := i) hV ψ v
  rw [surfaceRelation_comm_eq_prod] at h
  rw [← toAdd_prod, h, toAdd_one]

theorem toAdd_edge_flags_add_eq_zero (hU : IsProPFundamentalGroup p y i t) {A : Type} [AddCommGroup A] (ψ : F →* Multiplicative A) (e : Fin k) :
    (ψ (flagGroupGenerator y i (Sum.inl (e, false)))).toAdd + (ψ (flagGroupGenerator y i (Sum.inl (e, true)))).toAdd = 0 := by
  have h := edge_relation_map_eq_one hU ψ e
  rw [mul_inv_cancel_comm] at h
  rw [← toAdd_mul, h, toAdd_one]

end
end AbsoluteGrothendieck.NodalDataConverse
