import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.Linear.SczechSymbol
import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.Linear.DirectSum
noncomputable section
namespace ArtinAllFields.Kron
open Matrix NumberField
open ArtinSoluble.Z.K (Af Pl idem cob box CMTypeData Witt)
variable {E J J₁ J₂ A : Type} [Field E] [NumberField E] [Fintype J] [DecidableEq J] [Fintype J₁] [DecidableEq J₁] [Fintype J₂] [DecidableEq J₂]
  [CommRing A] {P : Set (Pl E)} {χ : Eˣ →* A} {μ : Set (Af E) → A}

variable (J) in
theorem IsSczechRelation.exists_lin [Nonempty J] (h : IsSczechRelation P χ μ) : ∃ c, (lin J P χ).IsCocycle (Fintype.card J) c ∧ HasSymbol P μ c :=
  (Lin.exists_cube h (Fintype.equivFin J).symm).imp fun _ k => ⟨k.1, 1, by simpa using k.2⟩

theorem exact_of_cube {n : ℕ} (o : Fin n ≃ J) {c} (h : (lin J P χ).IsCocycle n c)
    (z : ∀ U : J → Set (Af E), (∀ i, IsTest (punct P) (U i)) → cube o c (Set.univ.pi U) = 0) : (lin J P χ).IsExact c := by
  refine (Lin.geom J P χ).isExact (Lin.action J P χ) (by simpa using (Fintype.card_congr o).le) h fun _ t U l b u s => ?_
  obtain ⟨γ, rfl⟩ := Lin.exists_rows o l b
  refine (Lin.geom_cube_rows_eq_det_mul_cube o h γ u s).trans (mul_eq_zero_of_right _ ?_)
  have d := Lin.isDist_cube o h.toIsCochain
  obtain rfl | ⟨y, hy⟩ := U.eq_empty_or_nonempty
  · rw [Set.image_empty, d.empty]
  have : Nonempty J := (Function.ne_iff.1 (u.3 hy).1).nonempty
  exact (d.mono (Lin.pi_punct P)).ext_pi .zero (((Lin.action J P χ).test γ u).of_sub (Lin.act_gen P χ o γ s)) z

theorem exact_of_lt {n : ℕ} (lt : n < Fintype.card J) {c} (h : (lin J P χ).IsCocycle n c) : (lin J P χ).IsExact c :=
  (Lin.geom J P χ).isExact (Lin.action J P χ) lt.le h fun e => (lt.ne e).elim

theorem lin_prod (e : J₁ ⊕ J₂ ≃ J) {c₁ c₂ c} (h₁ : (lin J₁ P χ).IsCocycle (Fintype.card J₁) c₁) (h₂ : (lin J₂ P χ).IsCocycle (Fintype.card J₂) c₂)
    (h : (lin J P χ).IsCocycle (Fintype.card J) c) (s₁ : HasSymbol P μ c₁) (s₂ : HasSymbol P μ c₂) (s : HasSymbol P μ c) :
    (lin J₁ P χ).IsProd (lin J₂ P χ) (Fintype.card J₁) c₁ c₂ c (sumLinearVertex e) (sumVec e) := by
  obtain ⟨u₁, s₁⟩ := s₁
  obtain ⟨u₂, s₂⟩ := s₂
  generalize (Fintype.equivFin J₁).symm = o₁ at s₁
  generalize (Fintype.equivFin J₂).symm = o₂ at s₂
  obtain ⟨u, s⟩ := Lin.hasSymbol_any s (finSumFinEquiv.symm.trans ((o₁.sumCongr o₂).trans e))
  have a : (Lin.action J₁ P χ).Full := fun γ => ⟨γ, rfl⟩
  have b : (Lin.action J₂ P χ).Full := fun γ => ⟨γ, rfl⟩
  obtain ⟨p, hp, val⟩ := Lin.exists_cup (Lin.geom J₁ P χ) (Lin.geom J₂ P χ) a b h₁ h₂
  have hc : ((lin J₁ P χ).prod (lin J₂ P χ)).IsCocycle (Fintype.card J₁ + Fintype.card J₂) fun s W => c (s.map (sumLinearVertex e)) (AffineCocycles.split e ⁻¹' W) :=
    ⟨(Lin.mor_sum e).cochain h.toIsCochain, fun s l => funext fun W => congrFun (h.deg _ (by simpa [← Fintype.card_congr e] using l)) _,
      (Lin.mor_sum e).closed h.closed⟩
  refine ⟨u * u₁ * u₂, Exists.imp (fun k hk => ⟨hk.1, fun r U U' al t t' => ?_⟩) ((Lin.compat J₁ P χ).isExact_prod (Lin.compat J₂ P χ) a b
    (t₀ := Lin.rows o₁ 1) (t₀' := Lin.rows o₂ 1)
    (fun t l z => (Lin.exists_rows o₁ l z).imp fun γ k => by rw [k, Lin.map_rows, mul_inv_cancel])
    (fun t l z => (Lin.exists_rows o₂ l z).imp fun γ k => by rw [k, Lin.map_rows, mul_inv_cancel])
    (Lin.isCocycle_comb hc hp ((u * u₁ * u₂ : ℤˣ) : ℤ)) fun U U' t t' => ?_)⟩
  · rw [← hk.2 r _ al (t.prod t'), show sumVec e '' U ×ˢ U' = AffineCocycles.split e ⁻¹' U ×ˢ U' from (AffineCocycles.split e).symm.image_eq_preimage_symm _]
    simp only [val r U U' t t']; ring
  rw [Lin.gen_one] at t t'
  rw [Lin.Geom.geom_cube_apply, Lin.geom_prod_cube_join_rows_eq_kuhn, kuhn_sub, kuhn_const_mul, Lin.kuhn_sum]
  simp only [val _ U U' (t.mono Set.inter_subset_left) (t'.mono Set.inter_subset_left)]
  rw [Lin.kuhn_mul o₁ o₂ h₁.toIsCochain c₂ t]
  have := Lin.pow_sum e s s₁ s₂ (t.mono Set.inter_subset_right) (t'.mono Set.inter_subset_right)
  obtain rfl | rfl := Int.units_eq_one_or u <;> push_cast at this ⊢
  · linear_combination this
  · linear_combination -this

end ArtinAllFields.Kron
