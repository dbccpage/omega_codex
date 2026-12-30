import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SatoTateUniqueness.OpenSubgroups

open Filter Function Subgroup Matrix
open ModelCorollaries.Statement (Rep)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Unique.OpenP
open Image
variable {ι : Type} {G G' G'' Γ : Cpt} {F : ι → G → Prop} {F' : ι → G' → Prop} {F'' : ι → G'' → Prop} {γ : G →ₜ* Γ} {γ' : G' →ₜ* Γ} {γ'' : G'' →ₜ* Γ}
  {d : ℕ} {ρ : Rep G d} {ρ' : Rep G' d} {ρ'' : Rep G'' d}

def Central (ρ : Rep G d) : Prop := ∀ a ∈ DerivedGroupCentre G, ∃ c : ℂ, (ρ a).1 = c • 1
def Cond (ρ : Rep G d) : Prop := CentralIsogenyKernel G ≤ componentMapKernel ρ ∨ IrrOn Set.univ ρ ∧ (Central ρ ∨ LowRank d)

theorem central (i : IrrOn Set.univ ρ) (p : Primitive ρ) : Central ρ := fun a m => by
  obtain ⟨n1, n2, -⟩ := t_centre.2 G
  obtain ⟨O, e, -, pm, -, kl, pr⟩ := s_eig G d ρ i
  obtain ⟨χ, rfl⟩ := Finset.card_eq_one.1 (pr p)
  refine i.2 _ fun g _ => ?_
  have := kl (MulAut.conjNormal g⁻¹ ⟨a, m⟩ * ⟨a, m⟩⁻¹) fun ψ k => by
    rw [map_mul, ← FlatP.act_apply, Finset.mem_singleton.1 ((pm ψ k).2 g), Finset.mem_singleton.1 k, map_inv, mul_inv_cancel]
  have : ρ (g⁻¹ * a * g⁻¹⁻¹ * a⁻¹) = 1 := this
  rw [inv_inv, map_mul, map_inv, mul_inv_eq_one, mul_assoc, map_mul, map_inv, inv_mul_eq_iff_eq_mul, map_mul] at this
  exact congrArg Subtype.val this

theorem Central.good [(DerivedGroupCentre G).Normal] (h : Central ρ) (p : 0 < d) (hi : Hilbert G) : ∃ X : Subgroup (CircleCharacters (DerivedGroupCentre G)), Good X ∧ ann X ≤ componentMapKernel ρ := by
  let i : Fin d := ⟨0, p⟩
  have e (a : DerivedGroupCentre G) : (ρ a).1 = (ρ a).1 i i • 1 := by obtain ⟨c, e⟩ := h a a.2; rw [e]; simp
  have n (a : DerivedGroupCentre G) : (ρ a).1 i i ∈ Submonoid.unitSphere ℂ := by
    have := congrFun₂ (ρ a).2.2 i i
    rw [e] at this
    have : (Complex.normSq ((ρ a).1 i i) : ℂ) = 1 := by rw [← Complex.mul_conj]; simpa [mul_comm] using this
    rw [Complex.normSq_eq_norm_sq, Complex.ofReal_eq_one, pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero] at this
    exact mem_sphere_zero_iff_norm.2 this
  let χ : CircleCharacters (DerivedGroupCentre G) := .mk' (fun a => ⟨_, n a⟩) fun a b => Subtype.ext (by
    show (ρ (a * b)).1 i i = (ρ a).1 i i * (ρ b).1 i i
    rw [val_mul, e a]; simp)
  obtain ⟨_, _, -, -, -, od⟩ := s_order t_char t_centre (s_square t_centre s_two) d p
  refine ⟨_, s_sylow t_real G {χ} d hi (fun ψ k => ?_) p
    (fun ψ k => Finset.mem_singleton.1 k ▸ (od G χ ⟨ρ.comp (incl _), fun a x q => (congrArg (fun z => (ρ z).1) q).trans (e a)⟩).1) fun l q _ => by
      have := q.pos; rw [Finset.card_singleton]; omega, ?_⟩
  · obtain rfl := Finset.mem_singleton.1 k
    refine ⟨(((continuous_mats ρ).comp continuous_subtype_val).matrix_elem i i).subtype_mk _, fun g => Finset.mem_singleton.2 (MonoidHom.ext fun a => Subtype.ext ?_)⟩
    show (ρ (g⁻¹ * a * g⁻¹⁻¹)).1 i i = (ρ a).1 i i
    rw [val_mul, val_mul, e a, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, ← val_mul, mul_inv_cancel, val_one]
  · rintro _ ⟨a, m, rfl⟩
    have : (ρ a).1 i i = 1 := congrArg Subtype.val (CharacterStabilisers.mem_ann.1 ⟨a, m, rfl⟩ χ (subset_closure (by simp)))
    exact Subtype.ext ((e a).trans (by rw [this, one_smul]; rfl))

theorem image [(IdentityComponentCentre₂ G).Normal] (gen : Generic Γ) (sa : Same F F' γ γ') (ab : ∃ X : Subgroup (CircleCharacters (IdentityComponentCentre₂ G)), Good X ∧ ann X = IdentityComponentCentre₂ G ⊓ Der G) (hi : Hilbert G)
    (c : Cond ρ) (tw : SameFrobeniusEigenvalues F F' (tr ρ) (tr ρ')) : SameImage F F' γ γ' ρ ρ' := by
  obtain ⟨-, n2, -⟩ := t_centre.2 G
  have := gen.td
  obtain ⟨S, Φ, sub, s, a⟩ := sa.aligned
  obtain ⟨X, gX, aX⟩ := ab
  obtain ⟨Y, gY, aY⟩ : ∃ Y : Subgroup (CircleCharacters (DerivedGroupCentre G)), Good Y ∧ ann Y ≤ componentMapKernel ρ :=
    c.elim (fun l => (t_flat G hi).imp fun _ y => ⟨y.1, y.2.le.trans l⟩) fun c => c.2.elim (fun z => z.good c.1.1 hi) fun l =>
      (s_good t_dual t_flat (s_order t_char t_centre (s_square t_centre s_two)) s_eig (s_sylow t_real) s_mix G d ρ c.1).2 hi (.inr l)
  obtain ⟨Q, q⟩ := (t_s G G' Γ γ γ' S s Φ a).1
  obtain ⟨Q, q⟩ := t_cut G G' Γ γ γ' S s Φ a Q _ X q gX
  obtain ⟨Q, q⟩ := t_cut G G' Γ γ γ' S s Φ a Q _ Y (by rwa [aX] at q) gY
  obtain ⟨B, e, k⟩ := s_conj t_char G G' Γ γ γ' S s Φ Q _ d ρ ρ' a q aY fun g g' r => by simpa using sub g g' r _ _ (isCh_tr_rep ρ) (isCh_tr_rep ρ') tw 1
  refine ⟨B, e, ?_⟩
  filter_upwards [sa.classes.2.2 _ ρ'] with v p u u' f f'
  obtain ⟨g', r, e⟩ := k u
  exact e ▸ p u u' g' f f' (sub _ _ r)

theorem squarefree (i : IrrOn Set.univ ρ) : Squarefree d → CentralIsogenyKernel G ≤ componentMapKernel ρ := by
  obtain ⟨n1, n2, -⟩ := t_centre.2 G
  exact (s_good t_dual t_flat (s_order t_char t_centre (s_square t_centre s_two)) s_eig (s_sylow t_real) s_mix G d ρ i).1

theorem centre_iff (i : G →ₜ* G') (j : Injective i.toMonoidHom) (e : (G0 G).map i.toMonoidHom = G0 G') (x : G) : x ∈ DerivedGroupCentre G ↔ i x ∈ DerivedGroupCentre G' := by
  have d : (Der G).map i.toMonoidHom = Der G' := by rw [IsoP.map_cl, Subgroup.map_commutator, e]
  have mem (N : Subgroup G) : x ∈ N ↔ i x ∈ N.map i.toMonoidHom := (Subgroup.mem_map_iff_mem j).symm
  refine and_congr (and_congr ((mem _).trans (by rw [e]; rfl)) ⟨fun h y m => ?_, fun h y m => j ?_⟩) ((mem _).trans (by rw [d]; rfl))
  · obtain ⟨y, n, rfl⟩ := e.ge m
    exact (map_mul i y x).symm.trans ((congrArg i (h y n)).trans (map_mul i x y))
  · exact (map_mul i y x).trans ((h _ (e.le ⟨y, m, rfl⟩)).trans (map_mul i x y).symm)

theorem Cond.back (gen : Generic Γ) (sa : Same F F' γ γ') (tw : SameFrobeniusEigenvalues F F' (tr ρ) (tr ρ')) (c : Cond ρ') : Cond ρ := by
  have := gen.td
  obtain ⟨S, Φ, sub, hS, a⟩ := sa.aligned
  have t : AgreeOnRelated (Rel F F') (tr ρ) (tr ρ') := fun g g' r => by simpa using r _ _ (isCh_tr_rep ρ) (isCh_tr_rep ρ') tw 1
  have fl := (t_iso G G' Γ γ γ' S hS Φ a).1
  obtain ⟨⟨ins, φ, e⟩, -⟩ := a
  let K := G.sub _ (isClosed_continuousHomKer γ)
  let j : K →ₜ* G' := (incl _).comp (φ : componentMapKernel γ →ₜ* componentMapKernel γ')
  obtain ⟨B, b⟩ := (t_char K).2.2.2 d (ρ'.comp j) (ρ.comp (incl _)) (funext fun x => (t _ _ (sub _ _ (ins _ ((e _).2 ⟨x, rfl⟩)))).symm)
  have : ConnectedSpace K := isConnected_iff_connectedSpace.1 hS.1.2
  have tp : G0 K = ⊤ := SetLike.coe_injective (PreconnectedSpace.connectedComponent_eq_univ (1 : K))
  have le := (CyclicP.identityComponent_eq_ker hS.1).le
  refine c.imp (fun l x m => ?_) fun c => ⟨(sa.classes.2.1.irr _ _ _ _ t).2.2 c.1, c.2.imp_left fun z x m => ?_⟩
  · have : ρ' (j ⟨x, le m.1.1.1⟩) = 1 := l ((fl _ ((e _).2 ⟨⟨x, le m.1.1.1⟩, rfl⟩)).1 m)
    exact (b ⟨x, le m.1.1.1⟩).trans (by rw [ContinuousMonoidHom.comp_toFun, this, mul_one, mul_inv_cancel])
  · obtain ⟨c, q⟩ := z _ ((centre_iff j (Subtype.val_injective.comp φ.injective) (by
      rw [tp, CyclicP.identityComponent_eq_ker hS.2.1]
      exact Subgroup.ext fun y => ⟨fun ⟨z, _, e⟩ => e ▸ (φ z).2, fun m => ⟨φ.symm ⟨y, m⟩, trivial, congrArg Subtype.val (φ.apply_symm_apply _)⟩⟩) ⟨x, le m.1.1⟩).1
        ((centre_iff (G := K) (incl _) Subtype.val_injective (by
      rw [tp, CyclicP.identityComponent_eq_ker hS.1]
      exact Subgroup.ext fun y => ⟨fun ⟨z, _, e⟩ => e ▸ z.2, fun m => ⟨⟨y, m⟩, trivial, rfl⟩⟩) _).2 m))
    refine ⟨c, (congrArg Subtype.val (b ⟨x, le m.1.1⟩)).trans ?_⟩
    show B.1 * (ρ' (j _)).1 * star B.1 = _
    rw [q, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, B.2.2]

theorem third (ex : ∀ᶠ v in cofinite, ∃ u, F v u) (h : SameImage F F' γ γ' ρ ρ') (h' : SameImage F F'' γ γ'' ρ ρ'') : SameImage F' F'' γ' γ'' ρ' ρ'' := by
  obtain ⟨B, e, k⟩ := h
  obtain ⟨B', e', k'⟩ := h'
  have r : (Set.range fun g => (γ' g, B' * B⁻¹ * ρ' g * (B' * B⁻¹)⁻¹)) = Set.range fun g => (γ'' g, ρ'' g) := by
    refine (Set.range_comp (Prod.map id fun U => B' * B⁻¹ * U * (B' * B⁻¹)⁻¹) fun g => (γ' g, ρ' g)).trans ?_
    rw [← e, ← Set.range_comp, ← e']
    exact congrArg _ (funext fun g => Prod.ext rfl (by dsimp only [Function.comp, Prod.map]; group))
  refine ⟨_, r, ?_⟩
  filter_upwards [ex, k, k'] with v ⟨u, f⟩ k k' u' u'' f' f''
  obtain ⟨y, p⟩ := k u u' f f'
  obtain ⟨z, q⟩ := k' u u'' f f''
  obtain ⟨w, t⟩ := r.le ⟨y⁻¹, rfl⟩
  have t : ρ'' w = _ := congrArg Prod.snd t
  refine ⟨w * z, ?_⟩
  rw [show w * z * u'' * (w * z)⁻¹ = w * (z * u'' * z⁻¹) * w⁻¹ by group, map_mul, map_mul, map_inv, ← q, t, show u' = y⁻¹ * (y * u' * y⁻¹) * y⁻¹⁻¹ by group, map_mul, map_mul,
    map_inv ρ' y⁻¹, ← p]
  group

end GeneralLinearForms.Unique.OpenP
