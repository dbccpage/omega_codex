import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.Linear.ProductOfLattices
import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.Affine.DirectSum
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinAllFields.Kron.Lin
open ArtinSoluble.Z.K (Af Pl idem cob)
open Set
variable {E J J₁ J₂ A : Type} [Field E] [NumberField E] [Fintype J] [DecidableEq J] [Fintype J₁] [DecidableEq J₁] [Fintype J₂] [DecidableEq J₂]
  [CommRing A] {P : Set (Pl E)} {χ : Eˣ →* A} {μ : Set (Af E) → A} {a b n : ℕ} (e : J₁ ⊕ J₂ ≃ J) (o₁ : Fin a ≃ J₁) (o₂ : Fin b ≃ J₂)

theorem mor_sum : AffineCocycles.Mor ((lin J₁ P χ).prod (lin J₂ P χ)) (lin J P χ) (sumLinearVertex e) (AffineCocycles.split e) where
  homeo := AffineCocycles.homeo_split e
  dom y h := ⟨fun k => h.1.1 (funext fun i => congrFun k (e (.inl i))), fun k => h.1.2 (funext fun i => congrFun k (e (.inl i)))⟩
  allowed _ := trivial
  supp {s} _ _ z m := by
    simp only [Site.prod, lin, List.map_map] at m ⊢
    exact AffineCocycles.stable_sum e s (·.1.2) (·.2.2) m
  sym := by
    rintro _ (⟨_, ⟨γ, rfl⟩, rfl⟩ | ⟨_, ⟨γ, rfl⟩, rfl⟩) <;> [refine ⟨_, ⟨directSumGL e γ 1, rfl⟩, ?_⟩; refine ⟨_, ⟨directSumGL e 1 γ, rfl⟩, ?_⟩] <;>
      exact ⟨by simp [AffineCocycles.det_sum], fun _ => by simp [AffineCocycles.split_act, Prod.ext_iff], fun ⟨_, _⟩ => by simp [AffineCocycles.actVx_sum]⟩

theorem pow_sum {m m₁ m₂} (h : IsPow P μ m) (h₁ : IsPow P μ m₁) (h₂ : IsPow P μ m₂) {U U'} (u : IsTest (univ.pi fun _ => punct P) U)
    (u' : IsTest (univ.pi fun _ => punct P) U') : m (AffineCocycles.split e ⁻¹' U ×ˢ U') = m₁ U * m₂ U' := by
  have test {U U'} (u : IsTest (univ.pi fun _ => punct P) U) (u' : IsTest (univ.pi fun _ => punct P) U') :
      IsTest (univ.pi fun _ => punct P) (AffineCocycles.split (R := Af E) e ⁻¹' U ×ˢ U') :=
    AffineCocycles.test_preimage (AffineCocycles.homeo_split e) (fun _ h => e.surjective.forall.2 (Sum.forall.2 (by exact h))) (u.prod u')
  refine IsDist.ext_pi (m := fun U => m (AffineCocycles.split e ⁻¹' U ×ˢ U')) (fun _ _ x y d => ?_) (h₁.dist.mul_const _) u fun B hB => ?_
  · simp only [union_prod]; exact h.dist _ _ (test x u') (test y u') ((disjoint_prod.2 (.inl d)).preimage _)
  refine IsDist.ext_pi (m := fun U' => m (AffineCocycles.split e ⁻¹' univ.pi B ×ˢ U')) (fun _ _ x y d => ?_) (h₂.dist.const_mul _) u' fun B' hB' => ?_
  · simp only [prod_union]; exact h.dist _ _ (test (.pi hB) x) (test (.pi hB) y) ((disjoint_prod.2 (.inr d)).preimage _)
  have : AffineCocycles.split e ⁻¹' univ.pi B ×ˢ univ.pi B' = univ.pi (sumVec e (B, B')) := by ext; simp [e.surjective.forall, sumVec, AffineCocycles.split]
  rw [this, h.pi _ (e.surjective.forall.2 (by simp [sumVec, hB, hB'])), h₁.pi B hB, h₂.pi B' hB', ← e.prod_comp]
  simp [sumVec]

variable (E) in
def cv (o : Fin n ≃ J) (T : Finset (Fin n)) : LVx E J := (1, Submodule.span E ((fun i => Pi.single (o i) 1) '' T))

theorem hasSymbol_any {c : List (LVx E J) → _} (h : HasSymbol P μ c) (o : Fin n ≃ J) : ∃ u : ℤˣ, IsPow P μ fun U => (u : ℤ) * cube o c U := by
  obtain rfl : n = Fintype.card J := by simpa using Fintype.card_congr o
  obtain ⟨u, h⟩ := h
  have this (U) : cube (Fintype.equivFin J).symm c U = (Equiv.Perm.sign ((Fintype.equivFin J).symm.trans o.symm) : ℤ) • cube o c U := by
    rw [cube, cube, ← kuhn_perm]
    simp [image_image]
  exact ⟨u * Equiv.Perm.sign ((Fintype.equivFin J).symm.trans o.symm), by simpa [this, mul_assoc] using h⟩

variable (E) in
def cv₂ (T : Finset (Fin (a + b))) : LVx E J₁ × LVx E J₂ := (cv E o₁ {i | Fin.castAdd b i ∈ T}, cv E o₂ {j | Fin.natAdd a j ∈ T})

theorem geom_prod_cube_join_rows_eq_kuhn (f : _ → A) : ((geom J₁ P χ).prod (geom J₂ P χ)).cu f (join (rows o₁ 1) (rows o₂ 1)) = kuhn f (cv₂ E o₁ o₂) := by
  rw [join, rows_one, rows_one, List.map_ofFn, List.map_ofFn, ← List.ofFn_fin_append, Geom.cu, lattice_cube_ofFn_eq_kuhn, kuhn_map]
  refine congrArg _ (funext fun T => congrArg (a₂ := ((cv₂ E o₁ o₂ T).1.2, (cv₂ E o₁ o₂ T).2.2)) ((geom J₁ P χ).prod (geom J₂ P χ)).vx ?_)
  simp only [cv₂, cv, ← coord_eq]
  exact eq_of_forall_le_iff fun ⟨F, F'⟩ => by simp [Fin.forall_fin_add, kerP]

theorem kuhn_sum (c : List (LVx E J) → _ → A) (U) :
    kuhn (fun s => c (s.map (sumLinearVertex e)) U) (cv₂ E o₁ o₂) = cube (finSumFinEquiv.symm.trans ((o₁.sumCongr o₂).trans e)) c U := by
  rw [kuhn_map (c := (c · U))]
  refine congrArg _ (funext fun T => Prod.ext (Units.ext (by simp [sumLinearVertex, cv₂, cv, AffineCocycles.directSumGL_val])) (Submodule.ext fun f => ?_))
  simp only [sumLinearVertex, cv₂, cv, Submodule.mem_inf, Submodule.mem_comap, mem_coord]
  simp [Fin.forall_fin_add]

theorem kuhn_mul {c₁} (h : (lin J₁ P χ).IsCochain c₁) (c₂ : List (LVx E J₂) → _ → A) {U} (u : IsTest (punct P ∩ univ.pi fun _ => punct P) U) (U') :
    kuhn (fun s => c₁ ((s.take (a + 1)).map Prod.fst) U * c₂ ((s.drop a).map Prod.snd) U') (cv₂ E o₁ o₂) = cube o₁ c₁ U * cube o₂ c₂ U' := by
  refine (kuhn_cup (fun s t => c₁ (s.map Prod.fst) U * c₂ (t.map Prod.snd) U') (fun T T' => (cv E o₁ T, cv E o₂ T')) fun i s t hs => ?_).trans ?_
  · refine mul_eq_zero_of_left (h.supp _ U trivial (u.mono inter_subset_left) (Set.disjoint_left.2 fun y hy st => ((u.3 hy).2 (o₁ i) trivial).2 ?_)) _
    simpa using st.2 (Pi.single (o₁ i) 1) (List.forall_mem_map.2 (List.forall_mem_map.2 fun v m f hf => by
      obtain ⟨T, T', hi, rfl⟩ := hs v m
      simpa using (mem_coord o₁ T f).1 hf i hi))
  simp only [kuhn_const_mul, kuhn_mul_const]
  rw [kuhn_map (c := (c₁ · U)), kuhn_map (c := (c₂ · U'))]; rfl

end ArtinAllFields.Kron.Lin
