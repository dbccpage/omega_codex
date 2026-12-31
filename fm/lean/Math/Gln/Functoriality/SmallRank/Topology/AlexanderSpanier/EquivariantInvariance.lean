import Gln.Functoriality.SmallRank.Topology.AlexanderSpanier.Statements
import Gln.Functoriality.SmallRank.Topology.AlexanderSpanier.Defs
import Gln.Functoriality.SmallRank.HomologicalAlgebra.ArithmeticGroupCohomology.CocyclesAsFunctions
import Gln.Functoriality.SmallRank.HomologicalAlgebra.ArithmeticGroupCohomology.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.PGL2Cohomology.CompactCochains
import Gln.Functoriality.SmallRank.Topology.AlexanderSpanier.CompactlySupportedCochains
import Gln.Functoriality.SmallRank.Topology.AlexanderSpanier.WilderProperty
import Gln.Functoriality.SmallRank.Topology.AlexanderSpanier.StarShapedExhaustion
section
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.InvariantCochainEquivariance
open ArithmeticGroupCohomology.Top
variable {S D D' D'' Λ Γ : Type} [CommRing Λ] [Group Γ] [MulAction Γ S] [MulAction Γ D] [MulAction Γ D']
  [MulAction Γ D'']

variable (S D Λ Γ) in
abbrev InvariantCochainCohomology (q : ℕ) : Type :=
  cyc (invt Λ Γ (S := S) (D := D)) q ⧸ (coboundaryFamily₂ (invt Λ Γ) q).comap (cyc (invt Λ Γ) q).subtype

variable (Γ) in
def IsEquivariantFamily₂ (u : S → D' → D) : Prop := ∀ (γ : Γ) σ x, u (γ • σ) (γ • x) = γ • u σ x

theorem dif_invt {q : ℕ} {f : AlexanderSpanierCochain₂ S D Λ q} (hf : f ∈ invt Λ Γ q) : dif q f ∈ invt Λ Γ (q + 1) := by
  intro γ σ x
  show ∑ i : Fin (q + 2), (-1 : Λ) ^ (i : ℕ) * f (γ • σ) (fun j => γ • x (i.succAbove j)) =
    ∑ i : Fin (q + 2), (-1 : Λ) ^ (i : ℕ) * f σ fun j => x (i.succAbove j)
  exact Finset.sum_congr rfl fun i _ => by rw [hf γ σ]

theorem pmap_invt {u : S → D' → D} (hu : IsEquivariantFamily₂ Γ u) {q : ℕ} {f : AlexanderSpanierCochain₂ S D Λ q} (hf : f ∈ invt Λ Γ q) :
    pmap u q f ∈ invt Λ Γ q := by
  intro γ σ x
  show f (γ • σ) (fun i => u (γ • σ) (γ • x i)) = f σ fun i => u σ (x i)
  simp only [hu γ σ]
  exact hf γ σ _

theorem prism_invt {u v : S → D' → D} (hu : IsEquivariantFamily₂ Γ u) (hv : IsEquivariantFamily₂ Γ v) {q : ℕ} {f : AlexanderSpanierCochain₂ S D Λ (q + 1)}
    (hf : f ∈ invt Λ Γ (q + 1)) : prism u v q f ∈ invt Λ Γ q := by
  intro γ σ x
  show ∑ i : Fin (q + 1), (-1 : Λ) ^ (i : ℕ) * f (γ • σ) (fun j : Fin (q + 2) =>
      if (j : ℕ) ≤ i then u (γ • σ) (γ • x (i.predAbove j)) else v (γ • σ) (γ • x (i.predAbove j))) =
    ∑ i : Fin (q + 1), (-1 : Λ) ^ (i : ℕ) * f σ fun j : Fin (q + 2) =>
      if (j : ℕ) ≤ i then u σ (x (i.predAbove j)) else v σ (x (i.predAbove j))
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← hf γ σ]
  congr 2
  funext j
  split_ifs
  · exact hu γ σ _
  · exact hv γ σ _

theorem dif_pmap (u : S → D' → D) (q : ℕ) (f : AlexanderSpanierCochain₂ S D Λ q) : dif q (pmap u q f) = pmap u (q + 1) (dif q f) :=
  (alg S S D D' Λ).2.2.2.1 u q f

def cycMap (u : S → D' → D) (hu : IsEquivariantFamily₂ Γ u) (q : ℕ) :
    cyc (invt Λ Γ (S := S) (D := D)) q →ₗ[Λ] cyc (invt Λ Γ (S := S) (D := D')) q :=
  ((pmap u q).comp (cyc (invt Λ Γ (S := S) (D := D)) q).subtype).codRestrict _ fun c =>
    ⟨pmap_invt hu c.2.1, by
      show dif q (pmap u q c.1) = 0
      rw [dif_pmap, show dif q c.1 = 0 from c.2.2, map_zero]⟩

theorem coboundaries_comap_cocycleMap (u : S → D' → D) (hu : IsEquivariantFamily₂ Γ u) (q : ℕ) :
    (coboundaryFamily₂ (invt Λ Γ) q).comap (cyc (invt Λ Γ (S := S) (D := D)) q).subtype ≤
      ((coboundaryFamily₂ (invt Λ Γ) q).comap (cyc (invt Λ Γ (S := S) (D := D')) q).subtype).comap (cycMap u hu q) := by
  intro c hc
  cases q with
  | zero =>
    have h0 : c.1 = 0 := hc
    show pmap u 0 c.1 = 0
    rw [h0, map_zero]
  | succ q =>
    obtain ⟨b, hb, hbc⟩ := hc
    exact ⟨pmap u q b, pmap_invt hu hb, by
      show dif q (pmap u q b) = pmap u (q + 1) c.1
      rw [dif_pmap]; exact congrArg _ hbc⟩

def mapH (u : S → D' → D) (hu : IsEquivariantFamily₂ Γ u) (q : ℕ) : InvariantCochainCohomology S D Λ Γ q →ₗ[Λ] InvariantCochainCohomology S D' Λ Γ q :=
  Submodule.mapQ _ _ (cycMap u hu q) (coboundaries_comap_cocycleMap u hu q)

theorem invariantCohomologyMap_mk (u : S → D' → D) (hu : IsEquivariantFamily₂ Γ u) (q : ℕ) (c : cyc (invt Λ Γ (S := S) (D := D)) q) :
    mapH (Λ := Λ) u hu q (Submodule.mkQ _ c) = Submodule.mkQ _ (cycMap u hu q c) := rfl

theorem invariantCohomologyMap_eq_of_isEquivariantFamily (u v : S → D' → D) (hu : IsEquivariantFamily₂ Γ u) (hv : IsEquivariantFamily₂ Γ v) (q : ℕ) :
    mapH (Λ := Λ) (D := D) u hu q = mapH v hv q := by
  apply Submodule.linearMap_qext
  ext c : 1
  simp only [LinearMap.comp_apply, invariantCohomologyMap_mk]
  have hdc : dif q c.1 = 0 := c.2.2
  refine (Submodule.Quotient.eq _).2 ?_
  cases q with
  | zero =>
    have : pmap u 0 c.1 = pmap v 0 c.1 := (alg S S D D' Λ).2.2.2.2.2.1 u v c.1 hdc
    show cycMap u hu 0 c - cycMap v hv 0 c ∈ _
    have h2 : cycMap u hu 0 c - cycMap v hv 0 c = 0 := Subtype.ext (sub_eq_zero.2 this)
    rw [h2]
    exact Submodule.zero_mem _
  | succ q =>
    have h := (alg S S D D' Λ).2.2.2.2.1 v u q c.1
    rw [hdc, map_zero, add_zero] at h
    exact ⟨prism v u q c.1, prism_invt hv hu c.2.1, h.symm⟩

theorem invariantCohomologyMap_comp (u : S → D' → D) (v : S → D'' → D') (hu : IsEquivariantFamily₂ Γ u) (hv : IsEquivariantFamily₂ Γ v)
    (hw : IsEquivariantFamily₂ Γ fun σ x => u σ (v σ x)) (q : ℕ) :
    (mapH (Λ := Λ) v hv q).comp (mapH u hu q) = mapH (fun σ x => u σ (v σ x)) hw q := by
  apply Submodule.linearMap_qext
  ext c : 1
  rfl

theorem invariantCohomologyMap_id (hu : IsEquivariantFamily₂ Γ (fun (_ : S) (x : D) => x)) (q : ℕ) :
    mapH (Λ := Λ) (fun (_ : S) (x : D) => x) hu q = LinearMap.id := by
  apply Submodule.linearMap_qext
  ext c : 1
  rfl

def hEquiv (u : S → D' → D) (v : S → D → D') (hu : IsEquivariantFamily₂ Γ u) (hv : IsEquivariantFamily₂ Γ v) (q : ℕ) :
    InvariantCochainCohomology S D Λ Γ q ≃ₗ[Λ] InvariantCochainCohomology S D' Λ Γ q :=
  LinearEquiv.ofLinearMap (mapH u hu q) (mapH v hv q)
    (by
      have hw : IsEquivariantFamily₂ Γ fun σ x => v σ (u σ x) := fun γ σ x => by
        show v _ (u _ _) = _
        rw [hu, hv]
      have hi : IsEquivariantFamily₂ Γ (fun (_ : S) (x : D') => x) := fun _ _ _ => rfl
      rw [invariantCohomologyMap_comp v u hv hu hw, invariantCohomologyMap_eq_of_isEquivariantFamily _ _ hw hi, invariantCohomologyMap_id])
    (by
      have hw : IsEquivariantFamily₂ Γ fun σ x => u σ (v σ x) := fun γ σ x => by
        show u _ (v _ _) = _
        rw [hv, hu]
      have hi : IsEquivariantFamily₂ Γ (fun (_ : S) (x : D) => x) := fun _ _ _ => rfl
      rw [invariantCohomologyMap_comp u v hu hv hw, invariantCohomologyMap_eq_of_isEquivariantFamily _ _ hw hi, invariantCohomologyMap_id])

theorem hEquiv_mk (u : S → D' → D) (v : S → D → D') (hu : IsEquivariantFamily₂ Γ u) (hv : IsEquivariantFamily₂ Γ v) (q : ℕ)
    (c : cyc (invt Λ Γ (S := S) (D := D)) q) :
    hEquiv (Λ := Λ) u v hu hv q (Submodule.mkQ _ c) = Submodule.mkQ _ (cycMap u hu q c) := rfl

theorem exists_sec {W : Type} [MulAction Γ W] (hfree : ∀ (γ : Γ) (w : W), γ • w = w → γ = 1) :
    ∃ r : W → Γ, ∀ (γ : Γ) w, r (γ • w) = γ * r w := by
  classical
  have hex : ∀ w : W, ∃ g : Γ, g • (Quotient.out (Quotient.mk (MulAction.orbitRel Γ W) w)) = w := fun w => by
    have : Quotient.out (Quotient.mk (MulAction.orbitRel Γ W) w) ∈ MulAction.orbit Γ w :=
      (MulAction.orbitRel_apply).1 (Quotient.exact (Quotient.out_eq _))
    obtain ⟨g, hg⟩ := this
    refine ⟨g⁻¹, ?_⟩
    rw [← hg]
    exact inv_smul_smul g w
  choose r hr using hex
  refine ⟨r, fun γ w => ?_⟩
  have e : Quotient.mk (MulAction.orbitRel Γ W) (γ • w) = Quotient.mk (MulAction.orbitRel Γ W) w :=
    Quotient.sound (MulAction.orbitRel_apply.2 ⟨γ, rfl⟩)
  have h1 := hr (γ • w)
  rw [e] at h1
  have h2 := hr w
  set o := Quotient.out (Quotient.mk (MulAction.orbitRel Γ W) w)
  have h3 : ((γ * r w)⁻¹ * r (γ • w)) • o = o := by
    rw [mul_smul, h1, mul_inv_rev, mul_smul, inv_smul_smul]
    exact inv_smul_eq_iff.2 h2.symm
  have := hfree _ _ h3
  exact (inv_mul_eq_one.1 this).symm
end ArithmeticGroupCohomology.InvariantCochainEquivariance
end
end
section
open CategoryTheory groupCohomology
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.InvariantCochainEquivariance
open ArithmeticGroupCohomology.Top
open ArithmeticGroupCohomology.CocyclesAsFunctions
section eqv
variable {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

theorem same_val (f : A →+ B) (g : A →+ C) (h : ∀ a, f a = 0 ↔ g a = 0) (a a' : A) (e : f a = f a') : g a = g a' := by
  have : g (a - a') = 0 := (h _).1 (by rw [map_sub, e, sub_self])
  rwa [map_sub, sub_eq_zero] at this

def eqvOfSurj (f : A →+ B) (g : A →+ C) (hf : Function.Surjective f) (hg : Function.Surjective g)
    (h : ∀ a, f a = 0 ↔ g a = 0) : B ≃+ C where
  toFun b := g (Function.surjInv hf b)
  invFun c := f (Function.surjInv hg c)
  left_inv b := by
    have := same_val g f (fun a => (h a).symm) (Function.surjInv hg (g (Function.surjInv hf b)))
      (Function.surjInv hf b) (Function.surjInv_eq hg _)
    exact this.trans (Function.surjInv_eq hf b)
  right_inv c := by
    have := same_val f g h (Function.surjInv hf (f (Function.surjInv hg c)))
      (Function.surjInv hg c) (Function.surjInv_eq hf _)
    exact this.trans (Function.surjInv_eq hg c)
  map_add' b b' := by
    rw [← map_add]
    refine same_val f g h _ _ ?_
    rw [map_add, Function.surjInv_eq hf, Function.surjInv_eq hf, Function.surjInv_eq hf]

theorem eqvOfSurj_apply (f : A →+ B) (g : A →+ C) (hf : Function.Surjective f) (hg : Function.Surjective g)
    (h : ∀ a, f a = 0 ↔ g a = 0) (a : A) : eqvOfSurj f g hf hg h (f a) = g a :=
  same_val f g h _ _ (Function.surjInv_eq hf _)
end eqv
variable {S Λ Γ T : Type} [CommRing Λ] [CommRing T] [Group Γ] [MulAction Γ S]
variable (M : Rep.{0} T Γ) (E : (S → Λ) ≃+ M.V)

def th {j : ℕ} (c : AlexanderSpanierCochain₂ S Γ Λ j) : (Fin j → Γ) → M.V := fun γ => E fun s => c s (Fin.partialProd γ)

def iotaAuxiliary {j : ℕ} (h : (Fin j → Γ) → M.V) : AlexanderSpanierCochain₂ S Γ Λ j :=
  fun s g => E.symm (h fun i => (g i.castSucc)⁻¹ * g i.succ) ((g 0)⁻¹ • s)

theorem ith_mem_invt {j : ℕ} (h : (Fin j → Γ) → M.V) : iotaAuxiliary M E h ∈ invt Λ Γ j := by
  intro γ σ x
  show E.symm (h fun i => (γ • x i.castSucc)⁻¹ * (γ • x i.succ)) ((γ • x 0)⁻¹ • γ • σ) =
    E.symm (h fun i => (x i.castSucc)⁻¹ * x i.succ) ((x 0)⁻¹ • σ)
  have e1 : ∀ i : Fin j, (γ • x i.castSucc)⁻¹ * (γ • x i.succ) = (x i.castSucc)⁻¹ * x i.succ := fun i => by
    simp only [smul_eq_mul]; group
  have e2 : (γ • x 0)⁻¹ • γ • σ = (x 0)⁻¹ • σ := by
    rw [smul_smul]; congr 1; simp only [smul_eq_mul]; group
  simp only [e1, e2]

theorem th_ith_eq_self {j : ℕ} (h : (Fin j → Γ) → M.V) : th M E (iotaAuxiliary M E h) = h := by
  funext γ
  show (E fun s => E.symm (h fun i => (Fin.partialProd γ i.castSucc)⁻¹ * Fin.partialProd γ i.succ)
    ((Fin.partialProd γ 0)⁻¹ • s)) = h γ
  simp only [Fin.partialProd_right_inv, Fin.partialProd_zero, inv_one, one_smul]
  exact E.apply_symm_apply _

theorem ith_th_eq_self_of_mem_invt {j : ℕ} {c : AlexanderSpanierCochain₂ S Γ Λ j} (hc : c ∈ invt Λ Γ j) : iotaAuxiliary M E (th M E c) = c := by
  funext s g
  show E.symm (E fun s' => c s' (Fin.partialProd fun i => (g i.castSucc)⁻¹ * g i.succ)) ((g 0)⁻¹ • s) = c s g
  rw [E.symm_apply_apply]
  have h1 : (Fin.partialProd fun i : Fin j => (g i.castSucc)⁻¹ * g i.succ) = fun i => (g 0)⁻¹ • g i := by
    funext i
    have := congrFun (Fin.partialProd_left_inv g) i
    rw [Pi.smul_apply] at this
    exact eq_inv_smul_iff.2 this
  show c _ (Fin.partialProd fun i : Fin j => (g i.castSucc)⁻¹ * g i.succ) = c s g
  rw [h1]
  exact hc (g 0)⁻¹ s g

theorem th_zero {j : ℕ} {c : AlexanderSpanierCochain₂ S Γ Λ j} (hc : c ∈ invt Λ Γ j) (h : th M E c = 0) : c = 0 := by
  rw [← ith_th_eq_self_of_mem_invt M E hc, h]
  funext s g
  show E.symm 0 _ = 0
  rw [map_zero]; rfl

theorem th_add {j : ℕ} (c c' : AlexanderSpanierCochain₂ S Γ Λ j) : th M E (c + c') = th M E c + th M E c' := by
  funext γ
  exact map_add E (fun s => c s (Fin.partialProd γ)) (fun s => c' s (Fin.partialProd γ))

variable (hE : ∀ (γ : Γ) (F : S → Λ), E (fun s => F (γ⁻¹ • s)) = M.ρ γ (E F))
include hE

theorem th_dif {j : ℕ} {c : AlexanderSpanierCochain₂ S Γ Λ j} (hc : c ∈ invt Λ Γ j) :
    (inhomogeneousCochains.d M j).hom (th M E c) = th M E (dif j c) := by
  funext g
  rw [d_int]
  show _ = E fun s => ∑ i : Fin (j + 2), (-1 : Λ) ^ (i : ℕ) * c s fun k => Fin.partialProd g (i.succAbove k)
  have key : (fun s => ∑ i : Fin (j + 2), (-1 : Λ) ^ (i : ℕ) * c s fun k => Fin.partialProd g (i.succAbove k)) =
      (fun s => c s fun k => Fin.partialProd g k.succ) + ∑ m : Fin (j + 1), ((-1 : ℤ) ^ ((m : ℕ) + 1)) •
        fun s => c s (Fin.partialProd g ∘ m.succ.succAbove) := by
    funext s
    rw [Fin.sum_univ_succ]
    simp only [Pi.add_apply, Finset.sum_apply, Fin.val_zero, pow_zero, one_mul,
      Fin.succAbove_zero, Fin.val_succ, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
    rfl
  rw [key, map_add, map_sum]
  simp only [map_zsmul]
  congr 1
  · show M.ρ (g 0) (E fun s => c s (Fin.partialProd fun i => g i.succ)) = _
    rw [← hE]
    congr 1
    funext s
    have h1 := hc (g 0) ((g 0)⁻¹ • s) (Fin.partialProd fun i => g i.succ)
    rw [smul_inv_smul] at h1
    rw [← h1]
    congr 1
    funext k
    exact (Fin.partialProd_succ' g k).symm
  · refine Finset.sum_congr rfl fun m _ => ?_
    show _ • (E fun s => c s (Fin.partialProd (Fin.contractNth m (· * ·) g))) = _
    rw [Fin.partialProd_contractNth]

theorem th_cocycle {j : ℕ} (c : cyc (invt Λ Γ (S := S) (D := Γ)) j) : IsCoc M j (th M E c.1) := by
  show (inhomogeneousCochains.d M j).hom _ = 0
  rw [th_dif M E hE c.2.1, show dif j c.1 = 0 from c.2.2]
  funext γ
  exact map_zero E

def zMap (j : ℕ) : cyc (invt Λ Γ (S := S) (D := Γ)) j →+ cocycles M j :=
  AddMonoidHom.mk' (fun c => cocyclesMk (th M E c.1) (th_cocycle M E hE c)) fun a b => by
    apply (ModuleCat.mono_iff_injective (iCocycles M j)).1 inferInstance
    have e : ∀ c : cyc (invt Λ Γ (S := S) (D := Γ)) j, iCocycles M j (cocyclesMk (th M E c.1) (th_cocycle M E hE c)) =
        th M E c.1 := fun c => iCocycles_mk _ (th_cocycle M E hE c)
    rw [map_add, e, e, e]
    exact th_add M E a.1 b.1

theorem i_zMap {j : ℕ} (c : cyc (invt Λ Γ (S := S) (D := Γ)) j) :
    iCocycles M j (zMap M E hE j c) = th M E c.1 := iCocycles_mk _ (th_cocycle M E hE c)

def fMap (j : ℕ) : cyc (invt Λ Γ (S := S) (D := Γ)) j →+ groupCohomology M j :=
  (π M j).hom.toAddMonoidHom.comp (zMap M E hE j)

theorem fMap_surj (j : ℕ) : Function.Surjective (fMap M E hE j) := by
  intro x
  refine groupCohomology_induction_on x fun z => ?_
  have hd : dif j (iotaAuxiliary M E (iCocycles M j z)) = 0 := by
    apply th_zero M E (dif_invt (ith_mem_invt M E _))
    rw [← th_dif M E hE (ith_mem_invt M E _), th_ith_eq_self]
    exact d_hom_iCocycles_eq_zero M j z
  refine ⟨⟨iotaAuxiliary M E (iCocycles M j z), ith_mem_invt M E _, hd⟩, ?_⟩
  show π M j (zMap M E hE j _) = π M j z
  congr 1
  apply (ModuleCat.mono_iff_injective (iCocycles M j)).1 inferInstance
  rw [i_zMap]
  exact th_ith_eq_self M E _

theorem fMap_zero (j : ℕ) (c : cyc (invt Λ Γ (S := S) (D := Γ)) j) :
    fMap M E hE j c = 0 ↔ c.1 ∈ coboundaryFamily₂ (invt Λ Γ) j := by
  constructor
  · intro h
    have h1 := cob_of_pi M j (zMap M E hE j c) h
    rw [i_zMap] at h1
    cases j with
    | zero => exact th_zero M E c.2.1 h1
    | succ j =>
      obtain ⟨b, hb⟩ := h1
      refine ⟨iotaAuxiliary M E b, ith_mem_invt M E b, ?_⟩
      have h2 : dif j (iotaAuxiliary M E b) - c.1 = 0 := by
        apply th_zero M E (Submodule.sub_mem _ (dif_invt (ith_mem_invt M E b)) c.2.1)
        have e : th M E (dif j (iotaAuxiliary M E b) - c.1) + th M E c.1 = th M E (dif j (iotaAuxiliary M E b)) := by
          rw [← th_add, sub_add_cancel]
        rw [← th_dif M E hE (ith_mem_invt M E b), th_ith_eq_self, hb] at e
        exact add_eq_right.1 e
      exact sub_eq_zero.1 h2
  · intro h
    refine pi_of_cob M j (zMap M E hE j c) ?_
    rw [i_zMap]
    cases j with
    | zero =>
      have h0 : c.1 = 0 := h
      show th M E c.1 = 0
      rw [h0]
      funext γ
      exact map_zero E
    | succ j =>
      obtain ⟨b, hb, hbc⟩ := h
      refine ⟨th M E b, ?_⟩
      rw [th_dif M E hE hb]
      exact congrArg _ hbc

def groupCohomologyEquivInvariant (j : ℕ) : groupCohomology M j ≃+ InvariantCochainCohomology S Γ Λ Γ j :=
  eqvOfSurj (fMap M E hE j) (Submodule.mkQ _).toAddMonoidHom (fMap_surj M E hE j)
    (Submodule.mkQ_surjective _) fun c => by
      rw [fMap_zero]
      show _ ↔ Submodule.Quotient.mk c = 0
      rw [Submodule.Quotient.mk_eq_zero]
      rfl

theorem groupCohomologyEquivInvariant_pi (j : ℕ) (z : cocycles M j) (c : cyc (invt Λ Γ (S := S) (D := Γ)) j)
    (h : iCocycles M j z = th M E c.1) : groupCohomologyEquivInvariant M E hE j (π M j z) = Submodule.mkQ _ c := by
  have : z = zMap M E hE j c := by
    apply (ModuleCat.mono_iff_injective (iCocycles M j)).1 inferInstance
    rw [i_zMap]; exact h
  subst this
  exact eqvOfSurj_apply _ _ _ _ _ c
end ArithmeticGroupCohomology.InvariantCochainEquivariance
end
end
section
open CategoryTheory groupCohomology
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.InvariantCochainEquivariance
open ArithmeticGroupCohomology.Top
open ArithmeticGroupCohomology.CocyclesAsFunctions
variable {S D Λ Γ T : Type} [CommRing Λ] [CommRing T] [Group Γ] [MulAction Γ S] [MulAction Γ D]

def orb (x₀ : D) : S → Γ → D := fun _ g => g • x₀

theorem eqm_orb (x₀ : D) : IsEquivariantFamily₂ Γ (orb (Γ := Γ) (S := S) x₀) := fun γ _ x => mul_smul γ x x₀

variable (M : Rep.{0} T Γ) (E : (S → Λ) ≃+ M.V)

def tc (x₀ : D) {j : ℕ} (c : AlexanderSpanierCochain₂ S D Λ j) : (Fin j → Γ) → M.V :=
  fun γ => E fun s => c s fun i => Fin.partialProd γ i • x₀

variable (hE : ∀ (γ : Γ) (F : S → Λ), E (fun s => F (γ⁻¹ • s)) = M.ρ γ (E F))
include hE

def groupCohomologyEquivInvariantOfFamily (x₀ : D) (r : S → D → Γ) (hr : IsEquivariantFamily₂ Γ r) (j : ℕ) : groupCohomology M j ≃+ InvariantCochainCohomology S D Λ Γ j :=
  (groupCohomologyEquivInvariant M E hE j).trans (hEquiv (orb (Γ := Γ) x₀) r (eqm_orb x₀) hr j).symm.toAddEquiv

theorem groupCohomologyEquivInvariantOfFamily_pi (x₀ : D) (r : S → D → Γ) (hr : IsEquivariantFamily₂ Γ r) (j : ℕ) (z : cocycles M j)
    (c : cyc (invt Λ Γ (S := S) (D := D)) j) (h : iCocycles M j z = tc M E x₀ c.1) :
    groupCohomologyEquivInvariantOfFamily M E hE x₀ r hr j (π M j z) = Submodule.mkQ _ c := by
  have h1 := groupCohomologyEquivInvariant_pi M E hE j z (cycMap (orb (Γ := Γ) x₀) (eqm_orb x₀) j c) h
  show (hEquiv (Λ := Λ) (orb (Γ := Γ) x₀) r (eqm_orb x₀) hr j).symm (groupCohomologyEquivInvariant M E hE j (π M j z)) = _
  rw [h1, ← hEquiv_mk (orb (Γ := Γ) x₀) r (eqm_orb x₀) hr j c]
  exact LinearEquiv.symm_apply_apply _ _

theorem ex_z (x₀ : D) (j : ℕ) (c : cyc (invt Λ Γ (S := S) (D := D)) j) :
    ∃ z, iCocycles M j z = tc M E x₀ c.1 :=
  ⟨zMap M E hE j (cycMap (orb (Γ := Γ) x₀) (eqm_orb x₀) j c), i_zMap M E hE _⟩

theorem eqv_op (x₀ : D) (j : ℕ) (e : groupCohomology M j ≃+ InvariantCochainCohomology S D Λ Γ j)
    (he : ∀ z (c : cyc (invt Λ Γ (S := S) (D := D)) j), iCocycles M j z = tc M E x₀ c.1 →
      e (π M j z) = Submodule.mkQ _ c)
    (t : T) (A : (S → Λ) → S → Λ) (hA : ∀ F, E (A F) = t • E F) (x : groupCohomology M j)
    (c c' : cyc (invt Λ Γ (S := S) (D := D)) j) (hcc : ∀ s y, c'.1 s y = A (fun s => c.1 s y) s)
    (hx : e x = Submodule.mkQ _ c) : e (t • x) = Submodule.mkQ _ c' := by
  obtain ⟨z, hz⟩ := ex_z M E hE x₀ j c
  have h1 : x = π M j z := e.injective (hx.trans (he z c hz).symm)
  have h2 : t • π M j z = π M j (t • z) := (map_smul (π M j).hom t z).symm
  rw [h1, h2]
  refine he _ _ ?_
  have h3 : iCocycles M j (t • z) = t • iCocycles M j z := map_smul (iCocycles M j).hom t z
  rw [h3, hz]
  funext γ
  show t • (E fun s => c.1 s fun i => Fin.partialProd γ i • x₀) = E fun s => c'.1 s fun i => Fin.partialProd γ i • x₀
  rw [← hA]
  congr 1
  funext s
  rw [hcc]

theorem eqv_map {S₂ : Type} [MulAction Γ S₂] (M₂ : Rep.{0} T Γ) (E₂ : (S₂ → Λ) ≃+ M₂.V)
    (x₀ : D) (j : ℕ) (e : groupCohomology M j ≃+ InvariantCochainCohomology S D Λ Γ j)
    (he : ∀ z (c : cyc (invt Λ Γ (S := S) (D := D)) j), iCocycles M j z = tc M E x₀ c.1 →
      e (π M j z) = Submodule.mkQ _ c)
    (e₂ : groupCohomology M₂ j ≃+ InvariantCochainCohomology S₂ D Λ Γ j)
    (he₂ : ∀ z (c : cyc (invt Λ Γ (S := S₂) (D := D)) j), iCocycles M₂ j z = tc M₂ E₂ x₀ c.1 →
      e₂ (π M₂ j z) = Submodule.mkQ _ c)
    (f : Rep.res (MonoidHom.id Γ) M ⟶ M₂) (p : S₂ → S) (hf : ∀ F, f.hom (E F) = E₂ fun s => F (p s))
    (x : groupCohomology M j) (c : cyc (invt Λ Γ (S := S) (D := D)) j)
    (c' : cyc (invt Λ Γ (S := S₂) (D := D)) j) (hcc : ∀ s y, c'.1 s y = c.1 (p s) y)
    (hx : e x = Submodule.mkQ _ c) :
    e₂ ((groupCohomology.map (MonoidHom.id Γ) f j).hom x) = Submodule.mkQ _ c' := by
  obtain ⟨z, hz⟩ := ex_z M E hE x₀ j c
  have h1 : x = π M j z := e.injective (hx.trans (he z c hz).symm)
  have h2 : (groupCohomology.map (MonoidHom.id Γ) f j).hom (π M j z) =
      π M₂ j (cocyclesMap (MonoidHom.id Γ) f j z) := congr($(π_map (MonoidHom.id Γ) f j).hom z)
  rw [h1, h2]
  refine he₂ _ _ ?_
  rw [map_pi, hz]
  funext γ
  show f.hom (E fun s => c.1 s fun i => Fin.partialProd γ i • x₀) = E₂ fun s => c'.1 s fun i => Fin.partialProd γ i • x₀
  rw [hf]
  congr 1
  funext s
  rw [hcc]
end ArithmeticGroupCohomology.InvariantCochainEquivariance
end
end
section
open CategoryTheory groupCohomology
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.InvariantCochainEquivariance
open ArithmeticGroupCohomology.Top
variable {Γ 𝒢 : Type} [Group Γ] [Group 𝒢] (ι : Γ →* 𝒢) {K : Subgroup 𝒢} {n : ℕ}
variable {Λ T : Type} [CommRing Λ] [CommRing T] [Algebra Λ T]

def cosetOf₂ (K : Subgroup 𝒢) (g : 𝒢) : Cos ι K := (QuotientGroup.mk g : 𝒢 ⧸ K)

variable {ι}
theorem cosetMk_rep (σ : Cos ι K) : cosetOf₂ ι K (rep σ) = σ := QuotientGroup.out_eq' σ

theorem cmk_mul_of_mem (g k : 𝒢) (hk : k ∈ K) : cosetOf₂ ι K (g * k) = cosetOf₂ ι K g := QuotientGroup.mk_mul_of_mem g hk

theorem cmk_eq_iff {g g' : 𝒢} : cosetOf₂ ι K g = cosetOf₂ ι K g' ↔ g⁻¹ * g' ∈ K := QuotientGroup.eq

theorem smul_cosetMk (γ : Γ) (g : 𝒢) : γ • cosetOf₂ ι K g = cosetOf₂ ι K (ι γ * g) := rfl

theorem exists_rep_cmk_eq_mul (g : 𝒢) : ∃ k ∈ K, rep (cosetOf₂ ι K g) = g * k := by
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul K g
  exact ⟨k, k.2, hk⟩

variable (ι) (a : (Level.triv Λ K).Act T)

def toFn (F : Cos ι K → Λ) : Fn a Λ := ⟨fun g => F (cosetOf₂ ι K g), fun k g => by
  have e : cosetOf₂ ι K (g * k.1) = cosetOf₂ ι K g := cmk_mul_of_mem (K := K) g k.1 k.2
  have h1 : ((Level.triv Λ K).χ k).val = 1 := rfl
  show F (cosetOf₂ ι K (g * k.1)) = ((Level.triv Λ K).χ k).val • F (cosetOf₂ ι K g)
  rw [e, h1, one_smul]⟩

def ofFn (f : Fn a Λ) (σ : Cos ι K) : Λ := f.val (rep σ)

theorem fn_mul (f : Fn a Λ) (g k : 𝒢) (hk : k ∈ K) : f.val (g * k) = f.val g := by
  have h : f.val (g * k) = ((1 : K →* Λˣ) ⟨k, hk⟩).val • f.val g := f.2 ⟨k, hk⟩ g
  rw [h]
  simp

theorem ofFn_toFn (F : Cos ι K → Λ) : ofFn ι a (toFn ι a F) = F := by
  funext σ
  show F (cosetOf₂ ι K (rep σ)) = F σ
  rw [cosetMk_rep]

theorem toFn_ofFn (f : Fn a Λ) : toFn ι a (ofFn ι a f) = f := by
  apply Fn.ext
  intro g
  show f.val (rep (cosetOf₂ ι K g)) = f.val g
  obtain ⟨k, hk, e⟩ := exists_rep_cmk_eq_mul (ι := ι) g
  rw [e, fn_mul a f g k hk]

def eY (Y : Type) : (Y × Cos ι K → Λ) ≃+ (Y → Fn a Λ) where
  toFun F y := toFn ι a fun σ => F (y, σ)
  invFun f p := ofFn ι a (f p.1) p.2
  left_inv F := by
    funext p
    exact congrFun (ofFn_toFn ι a fun σ => F (p.1, σ)) p.2
  right_inv f := by
    funext y
    exact toFn_ofFn ι a (f y)
  map_add' F F' := rfl

def eU : (Unit × Cos ι K → Λ) ≃+ Fn a Λ where
  toFun F := toFn ι a fun σ => F ((), σ)
  invFun f p := ofFn ι a f p.2
  left_inv F := by
    funext p
    exact congrFun (ofFn_toFn ι a fun σ => F ((), σ)) p.2
  right_inv f := toFn_ofFn ι a f
  map_add' F F' := rfl

theorem eY_equivariant (Y : Type) [MulAction Γ Y] (γ : Γ) (F : Y × Cos ι K → Λ) :
    eY ι a Y (fun s => F (γ⁻¹ • s)) = (funRep Y (coef a Λ ι)).ρ γ (eY ι a Y F) := by
  funext y
  apply Fn.ext
  intro g
  show F (γ⁻¹ • y, cosetOf₂ ι K (ι γ⁻¹ * g)) = F (γ⁻¹ • y, cosetOf₂ ι K ((ι γ)⁻¹ * g))
  rw [map_inv]

theorem eU_equivariant (γ : Γ) (F : Unit × Cos ι K → Λ) :
    eU ι a (fun s => F (γ⁻¹ • s)) = (coef a Λ ι).ρ γ (eU ι a F) := by
  apply Fn.ext
  intro g
  show F (γ⁻¹ • (), cosetOf₂ ι K (ι γ⁻¹ * g)) = F ((), cosetOf₂ ι K ((ι γ)⁻¹ * g))
  rw [map_inv]

theorem transl_sum {N : Type} [AddCommGroup N] [Module Λ N] (x : MonoidAlgebra Λ 𝒢) (f : 𝒢 → N) (g : 𝒢) :
    transl N x f g = ∑ h ∈ x.coeff.support, x.coeff h • f (g * h) := by
  rw [transl, MonoidAlgebra.lift_apply]
  simp [Finsupp.sum, LinearMap.sum_apply, Finset.sum_apply, LinearMap.funLeft]

open Classical in
theorem hk_eq (t : T) (σ τ : Cos ι K) : hk (ι := ι) a t σ τ =
    ∑ h ∈ (a.op t).coeff.support, if cosetOf₂ ι K (rep σ * h) = τ then (a.op t).coeff h else 0 := by
  classical
  simp only [hk, cosetCoef]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun h _ => if_congr ?_ rfl rfl
  have e : ((rep σ)⁻¹ * rep τ)⁻¹ * h = (rep τ)⁻¹ * (rep σ * h) := by group
  rw [e, ← cmk_eq_iff (ι := ι), cosetMk_rep]
  exact eq_comm

theorem hecke_val (t : T) (G : Cos ι K → Λ) (g : 𝒢) :
    (t • toFn ι a G).val g = ∑ᶠ τ, hk (ι := ι) a t (cosetOf₂ ι K g) τ * G τ := by
  classical
  obtain ⟨k, hk', e⟩ := exists_rep_cmk_eq_mul (ι := ι) (K := K) g
  have h0 : (t • toFn ι a G).val g = (t • toFn ι a G).val (rep (cosetOf₂ ι K g)) := by
    rw [e, fn_mul a _ g k hk']
  rw [h0, Fn.smul_val, transl_sum]
  set σ := cosetOf₂ ι K g
  set x := a.op t
  set A := x.coeff.support.image fun h => cosetOf₂ ι K (rep σ * h)
  have hs : Function.support (fun τ => hk (ι := ι) a t σ τ * G τ) ⊆ (A : Set (Cos ι K)) := by
    intro τ hτ
    by_contra hA
    apply hτ
    have : hk (ι := ι) a t σ τ = 0 := by
      rw [hk_eq]
      refine Finset.sum_eq_zero fun h hh => if_neg fun he => hA ?_
      exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨h, hh, he⟩)
    simp [this]
  rw [finsum_eq_sum_of_support_subset _ hs]
  simp only [hk_eq, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h hh => ?_
  have hm : cosetOf₂ ι K (rep σ * h) ∈ A := Finset.mem_image.2 ⟨h, hh, rfl⟩
  simp only [ite_mul, zero_mul]
  rw [Finset.sum_ite_eq A (cosetOf₂ ι K (rep σ * h)), if_pos hm]
  rfl

theorem kprod_sum (Y : Type) (φ : Cos ι K → Cos ι K → Λ) (F : Y × Cos ι K → Λ) (y : Y) (σ : Cos ι K) :
    ∑ᶠ p, diagonalProductKernel Y φ (y, σ) p * F p = ∑ᶠ τ, φ σ τ * F (y, τ) := by
  classical
  have hs : Function.support (fun p => diagonalProductKernel Y φ (y, σ) p * F p) ⊆ Set.range fun τ : Cos ι K => (y, τ) := by
    intro p hp
    by_contra hr
    apply hp
    have : y ≠ p.1 := fun e => hr ⟨p.2, by rw [e]⟩
    simp [diagonalProductKernel, this]
  calc ∑ᶠ p, diagonalProductKernel Y φ (y, σ) p * F p
      = ∑ᶠ p ∈ Set.range (fun τ : Cos ι K => (y, τ)), diagonalProductKernel Y φ (y, σ) p * F p := by
        rw [finsum_mem_def, Set.indicator_eq_self.2 hs]
    _ = ∑ᶠ τ, diagonalProductKernel Y φ (y, σ) (y, τ) * F (y, τ) :=
        finsum_mem_range (f := fun p => diagonalProductKernel Y φ (y, σ) p * F p) (g := fun τ : Cos ι K => (y, τ))
          fun _ _ h => (Prod.ext_iff.1 h).2
    _ = _ := by simp [diagonalProductKernel]

theorem eY_hecke (Y : Type) (t : T) (F : Y × Cos ι K → Λ) :
    eY ι a Y (fun s => ∑ᶠ p, diagonalProductKernel Y (hk (ι := ι) a t) s p * F p) = t • eY ι a Y F := by
  funext y
  apply Fn.ext
  intro g
  show ∑ᶠ p, diagonalProductKernel Y (hk (ι := ι) a t) (y, cosetOf₂ ι K g) p * F p = (t • toFn ι a fun σ => F (y, σ)).val g
  rw [kprod_sum, hecke_val]

theorem eU_hecke (t : T) (F : Unit × Cos ι K → Λ) :
    eU ι a (fun s => ∑ᶠ p, diagonalProductKernel Unit (hk (ι := ι) a t) s p * F p) = t • eU ι a F := by
  apply Fn.ext
  intro g
  show ∑ᶠ p, diagonalProductKernel Unit (hk (ι := ι) a t) ((), cosetOf₂ ι K g) p * F p = (t • toFn ι a fun σ => F ((), σ)).val g
  rw [kprod_sum, hecke_val]

variable {ι}
theorem exists_r (X : Geom ι K n) (Y : Type) [MulAction Γ Y] :
    ∃ r : Y × Cos ι K → X.D → Γ, IsEquivariantFamily₂ Γ r := by
  have hfree : ∀ (γ : Γ) (w : (Y × Cos ι K) × X.D), γ • w = w → γ = 1 := by
    rintro γ ⟨⟨y, σ⟩, x⟩ h
    have hx : γ • x = x := congrArg Prod.snd h
    have hσ : γ • σ = σ := congrArg (fun w : (Y × Cos ι K) × X.D => w.1.2) h
    refine X.free γ x (rep σ) hx ?_
    apply cmk_eq_iff (ι := ι).1
    rw [← smul_cosetMk, cosetMk_rep, hσ]
  obtain ⟨r, hr⟩ := exists_sec hfree
  exact ⟨fun s x => r (s, x), fun γ s x => hr γ (s, x)⟩
end ArithmeticGroupCohomology.InvariantCochainEquivariance
end
end
section
open CategoryTheory groupCohomology
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.Top
open ArithmeticGroupCohomology.InvariantCochainEquivariance

theorem groupCohomologyComparison_holds : GroupCohomologyComparison := by
  intro Γ 𝒢 _ _ ι K n X Λ T _ _ _ a Y _ j
  obtain ⟨e⟩ := X.cell
  obtain ⟨x₀⟩ : Nonempty X.D := ⟨e.symm 0⟩
  obtain ⟨r₀, h₀⟩ := exists_r X Unit
  obtain ⟨r, hr⟩ := exists_r X Y
  refine ⟨groupCohomologyEquivInvariantOfFamily (coef a Λ ι) (eU ι a) (eU_equivariant ι a) x₀ r₀ h₀ j,
    groupCohomologyEquivInvariantOfFamily (funRep Y (coef a Λ ι)) (eY ι a Y) (eY_equivariant ι a Y) x₀ r hr j, ?_, ?_, ?_⟩
  · intro t x c hc c' hc' hcc hx
    subst hcc
    exact eqv_op (coef a Λ ι) (eU ι a) (eU_equivariant ι a) x₀ j _
      (fun z c h => groupCohomologyEquivInvariantOfFamily_pi _ _ (eU_equivariant ι a) x₀ r₀ h₀ j z c h) t
      (fun F s => ∑ᶠ p, diagonalProductKernel Unit (hk (ι := ι) a t) s p * F p) (eU_hecke ι a t) x ⟨c, hc⟩ ⟨_, hc'⟩
      (fun _ _ => rfl) hx
  · intro t x c hc c' hc' hcc hx
    subst hcc
    exact eqv_op (funRep Y (coef a Λ ι)) (eY ι a Y) (eY_equivariant ι a Y) x₀ j _
      (fun z c h => groupCohomologyEquivInvariantOfFamily_pi _ _ (eY_equivariant ι a Y) x₀ r hr j z c h) t
      (fun F s => ∑ᶠ p, diagonalProductKernel Y (hk (ι := ι) a t) s p * F p) (eY_hecke ι a Y t) x ⟨c, hc⟩ ⟨_, hc'⟩
      (fun _ _ => rfl) hx
  · intro x c hc c' hc' hcc hx
    subst hcc
    exact eqv_map (coef a Λ ι) (eU ι a) (eU_equivariant ι a) (funRep Y (coef a Λ ι)) (eY ι a Y) x₀ j _
      (fun z c h => groupCohomologyEquivInvariantOfFamily_pi _ _ (eU_equivariant ι a) x₀ r₀ h₀ j z c h) _
      (fun z c h => groupCohomologyEquivInvariantOfFamily_pi _ _ (eY_equivariant ι a Y) x₀ r hr j z c h)
      (constHom Y (coef a Λ ι)) (fun p => ((), p.2)) (fun _ => rfl) x ⟨c, hc⟩ ⟨_, hc'⟩ (fun _ _ => rfl) hx
end ArithmeticGroupCohomology.Top
end
end
section
open CategoryTheory groupCohomology
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.Dehomogenization
open ArithmeticGroupCohomology.Top
variable {Γ 𝒢 Λ : Type} [Group Γ] [Group 𝒢] [CommRing Λ] {ι : Γ →* 𝒢} {K : Subgroup 𝒢}

variable (Λ ι K) in
abbrev TrivialLevelCoefficients : Rep Λ Γ := coef (Level.triv Λ K).scalarHeckeAction Λ ι

def vl (f : (TrivialLevelCoefficients Λ ι K).V) : 𝒢 → Λ := Fn.val (T := Λ) (a := (Level.triv Λ K).scalarHeckeAction) (N := Λ) f

theorem trivialLevelCoefficients_ext_value {f f' : (TrivialLevelCoefficients Λ ι K).V} (h : ∀ g, vl f g = vl f' g) : f = f' := Fn.ext h

theorem vl_mul_of_mem₂ (f : (TrivialLevelCoefficients Λ ι K).V) (g : 𝒢) {k : 𝒢} (hk : k ∈ K) : vl f (g * k) = vl f g := by
  have := f.2 ⟨k, hk⟩ g
  exact this.trans (one_smul Λ _)

variable (Λ ι) in
def mkF (f : 𝒢 → Λ) (hf : ∀ h, ∀ k ∈ K, f (h * k) = f h) : (TrivialLevelCoefficients Λ ι K).V :=
  show (Level.triv Λ K).sub Λ from ⟨f, by
    intro k h
    exact (hf h k k.2).trans (one_smul Λ (f h)).symm⟩

theorem vl_mkF (f : 𝒢 → Λ) (hf : ∀ h, ∀ k ∈ K, f (h * k) = f h) : vl (mkF Λ ι f hf) = f := rfl

theorem rep_mk (h : 𝒢) : ∃ k ∈ K, rep (ι := ι) (QuotientGroup.mk h : 𝒢 ⧸ K) = h * k := by
  have e1 : @Eq (𝒢 ⧸ K) (QuotientGroup.mk (rep (ι := ι) (QuotientGroup.mk h : 𝒢 ⧸ K))) (QuotientGroup.mk h) :=
    Quotient.out_eq _
  rw [QuotientGroup.eq] at e1
  exact ⟨h⁻¹ * rep (ι := ι) (QuotientGroup.mk h : 𝒢 ⧸ K), by simpa using K.inv_mem e1, by group⟩

theorem mk_rep (σ : Cos ι K) : @Eq (Cos ι K) (QuotientGroup.mk (rep σ)) σ := Quotient.out_eq _

theorem smul_mk (γ : Γ) (g : 𝒢) : @Eq (Cos ι K) (γ • (show Cos ι K from QuotientGroup.mk g)) (QuotientGroup.mk (ι γ * g)) :=
  MulAction.Quotient.smul_mk (H := K) (ι γ) g

def hg {q : ℕ} (g : Fin (q + 1) → Γ) : Fin q → Γ := fun i => (g i.castSucc)⁻¹ * g i.succ

theorem upTo_eq {q : ℕ} (γ : Fin q → Γ) (i : Fin (q + 1)) : upTo γ i = Fin.partialProd γ i := rfl

theorem upTo_hg {q : ℕ} (g : Fin (q + 1) → Γ) (i : Fin (q + 1)) : upTo (hg g) i = (g 0)⁻¹ * g i := by
  induction i using Fin.induction with
  | zero => simp [upTo_eq]
  | succ i ih =>
    rw [upTo_eq] at *
    rw [Fin.partialProd_succ, ih]
    simp [hg, mul_assoc]

theorem hg_upTo {q : ℕ} (γ : Fin q → Γ) : hg (upTo γ) = γ := by
  funext i
  exact Fin.partialProd_right_inv γ i

variable {Y : Type} [MulAction Γ Y]

variable (ι K) in
def hom {q : ℕ} (f : (Fin q → Γ) → Y → (TrivialLevelCoefficients Λ ι K).V) : AlexanderSpanierCochain₂ (Y × Cos ι K) Γ Λ q :=
  fun p g => vl (f (hg g) ((g 0)⁻¹ • p.1)) ((ι (g 0))⁻¹ * rep p.2)

def dehom {q : ℕ} (F : AlexanderSpanierCochain₂ (Y × Cos ι K) Γ Λ q) : (Fin q → Γ) → Y → (TrivialLevelCoefficients Λ ι K).V :=
  fun g y => mkF Λ ι (fun h => F (y, (QuotientGroup.mk h : 𝒢 ⧸ K)) (upTo g)) fun h k hk => by
    simp only [QuotientGroup.mk_mul_of_mem h hk]

theorem hom_invt {q : ℕ} (f : (Fin q → Γ) → Y → (TrivialLevelCoefficients Λ ι K).V) : hom ι K f ∈ invt Λ Γ q := by
  intro γ p g
  show vl (f (hg fun i => γ • g i) ((γ • g 0)⁻¹ • (γ • p.1))) ((ι (γ • g 0))⁻¹ * rep (γ • p.2)) =
    vl (f (hg g) ((g 0)⁻¹ • p.1)) ((ι (g 0))⁻¹ * rep p.2)
  have h1 : hg (fun i => γ • g i) = hg g := by
    funext i; simp [hg, smul_eq_mul, mul_inv_rev, mul_assoc]
  have h2 : (γ • g 0)⁻¹ • (γ • p.1) = (g 0)⁻¹ • p.1 := by
    rw [smul_eq_mul, mul_inv_rev, mul_smul, inv_smul_smul]
  obtain ⟨k, hk, hr⟩ := ArithmeticGroupCohomology.MinimalHeightLines.out_smul γ p.2
  rw [h1, h2, hr, show (ι (γ • g 0))⁻¹ * (ι γ * rep p.2 * k) = (ι (g 0))⁻¹ * rep p.2 * k by
    simp [smul_eq_mul, mul_assoc], vl_mul_of_mem₂ _ _ hk]

theorem dehom_hom {q : ℕ} (f : (Fin q → Γ) → Y → (TrivialLevelCoefficients Λ ι K).V) : dehom (hom ι K f) = f := by
  funext g y
  apply trivialLevelCoefficients_ext_value
  intro h
  show vl (f (hg (upTo g)) ((upTo g 0)⁻¹ • y)) ((ι (upTo g 0))⁻¹ * rep (ι := ι) (QuotientGroup.mk h : 𝒢 ⧸ K)) = _
  obtain ⟨k, hk, hr⟩ := rep_mk (ι := ι) (K := K) h
  rw [hg_upTo, hr, upTo_eq, Fin.partialProd_zero]
  simp only [inv_one, one_smul, map_one, one_mul]
  exact vl_mul_of_mem₂ _ _ hk

theorem hom_dehom {q : ℕ} {F : AlexanderSpanierCochain₂ (Y × Cos ι K) Γ Λ q} (hF : F ∈ invt Λ Γ q) : hom ι K (dehom F) = F := by
  funext p g
  show F ((g 0)⁻¹ • p.1, (QuotientGroup.mk ((ι (g 0))⁻¹ * rep p.2) : 𝒢 ⧸ K)) (upTo (hg g)) = F p g
  have e1 : @Eq (Cos ι K) (QuotientGroup.mk ((ι (g 0))⁻¹ * rep p.2)) ((g 0)⁻¹ • p.2) := by
    rw [← map_inv, ← smul_mk, mk_rep]
  have e2 : upTo (hg g) = fun i => (g 0)⁻¹ • g i := funext (upTo_hg g)
  rw [e2]
  have := hF (g 0)⁻¹ p g
  rw [← this]
  congr 1
  exact Prod.ext rfl e1

end ArithmeticGroupCohomology.Dehomogenization
end
end
section
open CategoryTheory groupCohomology
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.Dehomogenization
open ArithmeticGroupCohomology.Top
variable {Γ 𝒢 Λ : Type} [Group Γ] [Group 𝒢] [CommRing Λ] {ι : Γ →* 𝒢} {K : Subgroup 𝒢}

theorem hg_succ {q : ℕ} (g : Fin (q + 2) → Γ) : hg (fun i => g i.succ) = fun i => hg g i.succ := by
  funext i; rfl

theorem hg_zero {q : ℕ} (g : Fin (q + 2) → Γ) : hg g 0 = (g 0)⁻¹ * g 1 := by
  simp [hg]

theorem hg_succAbove {q : ℕ} (g : Fin (q + 2) → Γ) (k : Fin (q + 1)) :
    hg (fun i => g (k.succ.succAbove i)) = Fin.contractNth k (· * ·) (hg g) := by
  funext i
  have hv : ∀ m : Fin (q + 1), ((k.succ.succAbove m : Fin (q + 2)) : ℕ) =
      if (m : ℕ) < (k : ℕ) + 1 then (m : ℕ) else (m : ℕ) + 1 := by
    intro m
    simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> simp
  have gv : ∀ a b : Fin (q + 2), (a : ℕ) = b → g a = g b := fun a b h => congrArg g (Fin.ext h)
  simp only [hg, Fin.contractNth]
  split_ifs with h1 h2
  · rw [gv (k.succ.succAbove i.castSucc) i.castSucc.castSucc
        (by rw [hv]; simp only [Fin.val_castSucc, Fin.val_succ] at *; split_ifs <;> omega),
      gv (k.succ.succAbove i.succ) i.castSucc.succ
        (by rw [hv]; simp only [Fin.val_castSucc, Fin.val_succ] at *; split_ifs <;> omega)]
  · rw [gv (k.succ.succAbove i.castSucc) i.castSucc.castSucc
        (by rw [hv]; simp only [Fin.val_castSucc, Fin.val_succ] at *; split_ifs <;> omega),
      gv (k.succ.succAbove i.succ) i.succ.succ
        (by rw [hv]; simp only [Fin.val_castSucc, Fin.val_succ] at *; split_ifs <;> omega),
      gv i.castSucc.succ i.succ.castSucc (by simp)]
    group
  · rw [gv (k.succ.succAbove i.castSucc) i.succ.castSucc
        (by rw [hv]; simp only [Fin.val_castSucc, Fin.val_succ] at *; split_ifs <;> omega),
      gv (k.succ.succAbove i.succ) i.succ.succ
        (by rw [hv]; simp only [Fin.val_castSucc, Fin.val_succ] at *; split_ifs <;> omega)]

variable {Y : Type} [MulAction Γ Y]

variable (Λ ι K) in
def evA (y : Y) (x : 𝒢) : (Y → (TrivialLevelCoefficients Λ ι K).V) →+ Λ where
  toFun φ := vl (φ y) x
  map_zero' := rfl
  map_add' _ _ := rfl

theorem evA_rho (y : Y) (x : 𝒢) (γ : Γ) (φ : Y → (TrivialLevelCoefficients Λ ι K).V) :
    evA Λ ι K y x ((funRep Y (TrivialLevelCoefficients Λ ι K)).ρ γ φ) = evA Λ ι K (γ⁻¹ • y) ((ι γ)⁻¹ * x) φ := rfl

theorem dif_hom {q : ℕ} (f : (Fin q → Γ) → Y → (TrivialLevelCoefficients Λ ι K).V) :
    dif q (hom ι K f) = hom ι K ((inhomogeneousCochains.d (funRep Y (TrivialLevelCoefficients Λ ι K)) q).hom f) := by
  funext p g
  show ∑ i : Fin (q + 2), (-1 : Λ) ^ (i : ℕ) * hom ι K f p (fun j => g (i.succAbove j)) =
    evA Λ ι K ((g 0)⁻¹ • p.1) ((ι (g 0))⁻¹ * rep p.2)
      ((inhomogeneousCochains.d (funRep Y (TrivialLevelCoefficients Λ ι K)) q).hom f (hg g))
  rw [CocyclesAsFunctions.d_int, map_add, map_sum, Fin.sum_univ_succ, evA_rho]
  congr 1
  · simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero]
    show vl (f (hg fun j => g j.succ) ((g (Fin.succ 0))⁻¹ • p.1)) ((ι (g (Fin.succ 0)))⁻¹ * rep p.2) =
      vl (f (fun i => hg g i.succ) ((hg g 0)⁻¹ • ((g 0)⁻¹ • p.1))) ((ι (hg g 0))⁻¹ * ((ι (g 0))⁻¹ * rep p.2))
    rw [hg_succ, hg_zero, Fin.succ_zero_eq_one, smul_smul,
      show ((g 0)⁻¹ * g 1)⁻¹ * (g 0)⁻¹ = (g 1)⁻¹ by group,
      show (ι ((g 0)⁻¹ * g 1))⁻¹ * ((ι (g 0))⁻¹ * rep p.2) = (ι (g 1))⁻¹ * rep p.2 by simp [mul_assoc]]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_zsmul, ← hg_succAbove, zsmul_eq_mul]
    have e0 : g (k.succ.succAbove 0) = g 0 := by rw [Fin.succ_succAbove_zero]
    show _ = _ * vl (f (hg fun i => g (k.succ.succAbove i)) ((g 0)⁻¹ • p.1)) ((ι (g 0))⁻¹ * rep p.2)
    show _ * vl (f (hg fun i => g (k.succ.succAbove i)) ((g (k.succ.succAbove 0))⁻¹ • p.1))
      ((ι (g (k.succ.succAbove 0)))⁻¹ * rep p.2) = _
    rw [e0, Fin.val_succ]
    push_cast
    rfl

end ArithmeticGroupCohomology.Dehomogenization
end
end
section
open CategoryTheory groupCohomology
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.Dehomogenization
open ArithmeticGroupCohomology.Top
variable {Γ 𝒢 Λ : Type} [Group Γ] [Group 𝒢] [CommRing Λ] {ι : Γ →* 𝒢} {K : Subgroup 𝒢} {n : ℕ}
variable (X : Geom ι K n)

variable (Λ) in
def bV : (X.Lin ⊕ X.Pln → (TrivialLevelCoefficients Λ ι K).V) →ₗ[Λ] (X.Flag → (TrivialLevelCoefficients Λ ι K).V) := (X.bdry (TrivialLevelCoefficients Λ ι K)).hom.toLinearMap

variable (Λ) in
def prj : (X.Flag → (TrivialLevelCoefficients Λ ι K).V) →ₗ[Λ] (X.stein (TrivialLevelCoefficients Λ ι K)).V :=
  Submodule.mkQ (LinearMap.range (X.bdry (TrivialLevelCoefficients Λ ι K)).hom.toLinearMap)

theorem prj_bV_eq_zero (φ : X.Lin ⊕ X.Pln → (TrivialLevelCoefficients Λ ι K).V) : prj Λ X (bV Λ X φ) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).2 ⟨φ, rfl⟩

theorem prj_zero {v : X.Flag → (TrivialLevelCoefficients Λ ι K).V} (h : prj Λ X v = 0) : ∃ φ, bV Λ X φ = v :=
  (Submodule.Quotient.mk_eq_zero _).1 h

theorem prj_surj : Function.Surjective (prj Λ X) := Submodule.mkQ_surjective _

theorem d_prj {q : ℕ} (c : (Fin q → Γ) → X.Flag → (TrivialLevelCoefficients Λ ι K).V) :
    (inhomogeneousCochains.d (X.stein (TrivialLevelCoefficients Λ ι K)) q).hom (fun g => prj Λ X (c g)) =
      fun g => prj Λ X ((inhomogeneousCochains.d (funRep X.Flag (TrivialLevelCoefficients Λ ι K)) q).hom c g) := by
  funext g
  rw [CocyclesAsFunctions.d_int, CocyclesAsFunctions.d_int, map_add, map_sum]
  congr 1

def inlLineCoset (p : X.Lin × Cos ι K) : (X.Lin ⊕ X.Pln) × Cos ι K := (.inl p.1, p.2)
def inrPlaneCoset (p : X.Pln × Cos ι K) : (X.Lin ⊕ X.Pln) × Cos ι K := (.inr p.1, p.2)

def bE {D : Type} (q : ℕ) (a : AlexanderSpanierCochain₂ (X.Lin × Cos ι K) D Λ q) (b : AlexanderSpanierCochain₂ (X.Pln × Cos ι K) D Λ q) :
    AlexanderSpanierCochain₂ (X.Flag × Cos ι K) D Λ q := pull (flL X) q a - pull (flagToPlane X) q b

theorem homogenise_vertexBoundary {q : ℕ} (W : (Fin q → Γ) → X.Lin ⊕ X.Pln → (TrivialLevelCoefficients Λ ι K).V) :
    hom ι K (fun g => bV Λ X (W g)) =
      bE X q (pull (inlLineCoset X) q (hom ι K W)) (pull (inrPlaneCoset X) q (hom ι K W)) := by
  funext p g
  rfl

def comb {q : ℕ} (a : AlexanderSpanierCochain₂ (X.Lin × Cos ι K) Γ Λ q) (b : AlexanderSpanierCochain₂ (X.Pln × Cos ι K) Γ Λ q) (g : Fin q → Γ) :
    X.Lin ⊕ X.Pln → (TrivialLevelCoefficients Λ ι K).V := Sum.elim (dehom a g) (dehom b g)

theorem dehomogenise_edgeBoundary {q : ℕ} (a : AlexanderSpanierCochain₂ (X.Lin × Cos ι K) Γ Λ q) (b : AlexanderSpanierCochain₂ (X.Pln × Cos ι K) Γ Λ q) (g : Fin q → Γ) :
    dehom (bE X q a b) g = bV Λ X (comb X a b g) := by
  funext p
  apply trivialLevelCoefficients_ext_value
  intro h
  rfl

variable {Y : Type} [MulAction Γ Y]

theorem hom_sub {q : ℕ} (f f' : (Fin q → Γ) → Y → (TrivialLevelCoefficients Λ ι K).V) :
    hom ι K (f - f') = hom ι K f - hom ι K f' := rfl

theorem dehom_add {q : ℕ} (F F' : AlexanderSpanierCochain₂ (Y × Cos ι K) Γ Λ q) (g : Fin q → Γ) :
    dehom (F + F') g = dehom F g + dehom F' g := by
  funext y
  apply trivialLevelCoefficients_ext_value
  intro h
  rfl

theorem dehom_zero {q : ℕ} (g : Fin q → Γ) : dehom (0 : AlexanderSpanierCochain₂ (Y × Cos ι K) Γ Λ q) g = 0 := by
  funext y
  apply trivialLevelCoefficients_ext_value
  intro h
  rfl

theorem dehom_dif {q : ℕ} {Q : AlexanderSpanierCochain₂ (Y × Cos ι K) Γ Λ q} (hQ : Q ∈ invt Λ Γ q) :
    dehom (dif q Q) = (inhomogeneousCochains.d (funRep Y (TrivialLevelCoefficients Λ ι K)) q).hom (dehom Q) := by
  conv_lhs => rw [← hom_dehom hQ, dif_hom, dehom_hom]

end ArithmeticGroupCohomology.Dehomogenization
end
end
section
open CategoryTheory groupCohomology
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.Dehomogenization
open ArithmeticGroupCohomology.Top
open ArithmeticGroupCohomology.InvariantCochainEquivariance
variable {Γ 𝒢 Λ : Type} [Group Γ] [Group 𝒢] [CommRing Λ] {ι : Γ →* 𝒢} {K : Subgroup 𝒢} {n : ℕ}
variable {D : Type} [MulAction Γ D]

def sY {Y : Type} (s : Cos ι K × D → Γ) (p : Y × Cos ι K) (x : D) : Γ := s (p.2, x)
def orbitMapAtBasePoint {Y : Type} (x₀ : D) (_p : Y × Cos ι K) (h : Γ) : D := h • x₀
def sectionCompOrbitMap {Y : Type} (s : Cos ι K × D → Γ) (x₀ : D) (p : Y × Cos ι K) (h : Γ) : Γ := s (p.2, h • x₀)
def iY {Y : Type} (_p : Y × Cos ι K) (h : Γ) : Γ := h

section eqm
variable {Y : Type} [MulAction Γ Y] {s : Cos ι K × D → Γ} (hs : ∀ (γ : Γ) w, s (γ • w) = γ * s w) (x₀ : D)
include hs

theorem eqm_sY : IsEquivariantFamily₂ Γ (sY (Y := Y) s) := fun γ p x => hs γ (p.2, x)

theorem eqm_wY : IsEquivariantFamily₂ Γ (sectionCompOrbitMap (Y := Y) s x₀) := fun γ p h => by
  show s (γ • p.2, (γ • h) • x₀) = γ * s (p.2, h • x₀)
  rw [← hs γ (p.2, h • x₀), smul_eq_mul, mul_smul]
  rfl
omit hs

theorem eqm_vY : IsEquivariantFamily₂ Γ (orbitMapAtBasePoint (Y := Y) (ι := ι) (K := K) x₀) := fun γ _ h => by
  show (γ • h) • x₀ = γ • h • x₀
  rw [smul_eq_mul, mul_smul]

theorem eqm_iY : IsEquivariantFamily₂ Γ (iY (Y := Y) (ι := ι) (K := K)) := fun _ _ _ => rfl
end eqm

theorem pmap_zero_prism {S D' D : Type} (u v : S → D' → D) (f : AlexanderSpanierCochain₂ S D Λ 0) :
    pmap v 0 f - pmap u 0 f = prism u v 0 (dif 0 f) := by
  funext σ x
  have hx : ∀ i : Fin 1, i = 0 := fun i => Subsingleton.elim _ _
  show f σ (fun i => v σ (x i)) - f σ (fun i => u σ (x i)) =
    ∑ i : Fin 1, (-1 : Λ) ^ (i : ℕ) * ∑ k : Fin 2, (-1 : Λ) ^ (k : ℕ) * f σ fun l =>
      if ((k.succAbove l : Fin 2) : ℕ) ≤ i then u σ (x (i.predAbove (k.succAbove l)))
      else v σ (x (i.predAbove (k.succAbove l)))
  rw [Fin.sum_univ_one, Fin.sum_univ_two]
  have e1 : (fun l : Fin 1 => if (((0 : Fin 2).succAbove l : Fin 2) : ℕ) ≤ ((0 : Fin 1) : ℕ)
      then u σ (x ((0 : Fin 1).predAbove ((0 : Fin 2).succAbove l)))
      else v σ (x ((0 : Fin 1).predAbove ((0 : Fin 2).succAbove l)))) = fun i => v σ (x i) := by
    funext l
    rw [hx l, if_neg (by simp)]
    congr 2
  have e2 : (fun l : Fin 1 => if (((1 : Fin 2).succAbove l : Fin 2) : ℕ) ≤ ((0 : Fin 1) : ℕ)
      then u σ (x ((0 : Fin 1).predAbove ((1 : Fin 2).succAbove l)))
      else v σ (x ((0 : Fin 1).predAbove ((1 : Fin 2).succAbove l)))) = fun i => u σ (x i) := by
    funext l
    rw [hx l, if_pos (by simp)]
    congr 2
  rw [e1, e2]
  simp [sub_eq_add_neg]

section geom
variable (X : Geom ι K n) {s : Cos ι K × X.D → Γ} (hs : ∀ (γ : Γ) w, s (γ • w) = γ * s w) (x₀ : X.D)

theorem prism_edgeBoundary (q : ℕ) (A : AlexanderSpanierCochain₂ (X.Lin × Cos ι K) Γ Λ (q + 1)) (B : AlexanderSpanierCochain₂ (X.Pln × Cos ι K) Γ Λ (q + 1)) :
    prism (sectionCompOrbitMap s x₀) iY q (bE X (q + 1) A B) =
      bE X q (prism (sectionCompOrbitMap s x₀) iY q A) (prism (sectionCompOrbitMap s x₀) iY q B) := by
  rw [bE, map_sub]
  rfl

theorem pmap_sY_bE (q : ℕ) (a : AlexanderSpanierCochain₂ (X.Lin × Cos ι K) Γ Λ q) (b : AlexanderSpanierCochain₂ (X.Pln × Cos ι K) Γ Λ q) :
    pmap (sY s) q (bE X q a b) = bE X q (pmap (sY s) q a) (pmap (sY s) q b) := by
  rw [bE, map_sub]
  rfl

theorem pmap_vY_bE (q : ℕ) (a : AlexanderSpanierCochain₂ (X.Lin × Cos ι K) X.D Λ q) (b : AlexanderSpanierCochain₂ (X.Pln × Cos ι K) X.D Λ q) :
    pmap (orbitMapAtBasePoint x₀) q (bE X q a b) = bE X q (pmap (orbitMapAtBasePoint x₀) q a) (pmap (orbitMapAtBasePoint x₀) q b) := by
  rw [bE, map_sub]
  rfl

include hs in
theorem exists_mem_coboundaries_of_homotopy {j : ℕ} {F : AlexanderSpanierCochain₂ (X.Flag × Cos ι K) Γ Λ j} (hF : F ∈ invt Λ Γ j)
    {A : AlexanderSpanierCochain₂ (X.Lin × Cos ι K) Γ Λ (j + 1)} {B : AlexanderSpanierCochain₂ (X.Pln × Cos ι K) Γ Λ (j + 1)}
    (hA : A ∈ invt Λ Γ (j + 1)) (hB : B ∈ invt Λ Γ (j + 1)) (hd : dif j F = bE X (j + 1) A B) :
    ∃ P ∈ coboundaryFamily₂ (invt Λ Γ (S := X.Flag × Cos ι K) (D := Γ)) j,
    ∃ A' ∈ invt Λ Γ (S := X.Lin × Cos ι K) (D := Γ) j, ∃ B' ∈ invt Λ Γ (S := X.Pln × Cos ι K) (D := Γ) j,
      F = pmap (sectionCompOrbitMap s x₀) j F + P + bE X j A' B' := by
  cases j with
  | zero =>
    refine ⟨0, Submodule.zero_mem _, _, prism_invt (eqm_wY hs x₀) (eqm_iY) hA, _, prism_invt (eqm_wY hs x₀) (eqm_iY) hB, ?_⟩
    have h := pmap_zero_prism (Λ := Λ) (sectionCompOrbitMap (Y := X.Flag) s x₀) (iY (Y := X.Flag) (ι := ι) (K := K)) F
    rw [hd, prism_edgeBoundary] at h
    rw [add_zero, ← h]
    exact (add_sub_cancel _ _).symm
  | succ q =>
    refine ⟨_, ⟨prism (sectionCompOrbitMap s x₀) iY q F, prism_invt (eqm_wY hs x₀) (eqm_iY) hF, rfl⟩,
      _, prism_invt (eqm_wY hs x₀) (eqm_iY) hA, _, prism_invt (eqm_wY hs x₀) (eqm_iY) hB, ?_⟩
    have h := (alg (X.Flag × Cos ι K) (X.Flag × Cos ι K) Γ Γ Λ).2.2.2.2.1 (sectionCompOrbitMap s x₀) iY q F
    rw [hd, prism_edgeBoundary] at h
    rw [add_assoc, ← h]
    exact (add_sub_cancel _ _).symm
end geom

end ArithmeticGroupCohomology.Dehomogenization
end
end
section
open CategoryTheory groupCohomology
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.Dehomogenization
open ArithmeticGroupCohomology.Top
open ArithmeticGroupCohomology.InvariantCochainEquivariance
variable {Γ 𝒢 Λ : Type} [Group Γ] [Group 𝒢] [CommRing Λ] {ι : Γ →* 𝒢} {K : Subgroup 𝒢} {n : ℕ}
variable (X : Geom ι K n) (s : Cos ι K × X.D → Γ)

def R1 {j : ℕ} (c : (Fin j → Γ) → (X.stein (TrivialLevelCoefficients Λ ι K)).V) (e : AlexanderSpanierCochain₂ (X.Flag × Cos ι K) X.D Λ j) : Prop :=
  ∃ (Z : (Fin j → Γ) → X.Flag → (TrivialLevelCoefficients Λ ι K).V) (W : (Fin (j + 1) → Γ) → X.Lin ⊕ X.Pln → (TrivialLevelCoefficients Λ ι K).V),
    (∀ g, prj Λ X (Z g) = c g) ∧
    (∀ g, bV Λ X (W g) = (inhomogeneousCochains.d (funRep X.Flag (TrivialLevelCoefficients Λ ι K)) j).hom Z g) ∧
    e = pmap (sY s) j (hom ι K Z)

theorem r1_exists {j : ℕ} (c : (Fin j → Γ) → (X.stein (TrivialLevelCoefficients Λ ι K)).V)
    (hc : (inhomogeneousCochains.d (X.stein (TrivialLevelCoefficients Λ ι K)) j).hom c = 0) : ∃ e, R1 X s c e := by
  choose Z hZ using fun g => prj_surj (Λ := Λ) X (c g)
  have h1 : ∀ g, prj Λ X ((inhomogeneousCochains.d (funRep X.Flag (TrivialLevelCoefficients Λ ι K)) j).hom Z g) = 0 := by
    intro g
    have h2 := congrFun (d_prj X Z) g
    have e : (fun g => prj Λ X (Z g)) = c := funext hZ
    rw [e, hc] at h2
    exact h2.symm
  choose W hW using fun g => prj_zero X (h1 g)
  exact ⟨_, Z, W, hZ, hW, rfl⟩

theorem inl_invt {Dd : Type} [MulAction Γ Dd] {q : ℕ} {f : AlexanderSpanierCochain₂ ((X.Lin ⊕ X.Pln) × Cos ι K) Dd Λ q}
    (hf : f ∈ invt Λ Γ q) : pull (inlLineCoset X) q f ∈ invt Λ Γ q := fun γ p x => hf γ (inlLineCoset X p) x

theorem inr_invt {Dd : Type} [MulAction Γ Dd] {q : ℕ} {f : AlexanderSpanierCochain₂ ((X.Lin ⊕ X.Pln) × Cos ι K) Dd Λ q}
    (hf : f ∈ invt Λ Γ q) : pull (inrPlaneCoset X) q f ∈ invt Λ Γ q := fun γ p x => hf γ (inrPlaneCoset X p) x

variable {s} in
theorem dif_hom_eq_bE {j : ℕ} {Z : (Fin j → Γ) → X.Flag → (TrivialLevelCoefficients Λ ι K).V}
    {W : (Fin (j + 1) → Γ) → X.Lin ⊕ X.Pln → (TrivialLevelCoefficients Λ ι K).V}
    (hW : ∀ g, bV Λ X (W g) = (inhomogeneousCochains.d (funRep X.Flag (TrivialLevelCoefficients Λ ι K)) j).hom Z g) :
    dif j (hom ι K Z) = bE X (j + 1) (pull (inlLineCoset X) (j + 1) (hom ι K W)) (pull (inrPlaneCoset X) (j + 1) (hom ι K W)) := by
  have e1 : (inhomogeneousCochains.d (funRep X.Flag (TrivialLevelCoefficients Λ ι K)) j).hom Z = fun g => bV Λ X (W g) :=
    funext fun g => (hW g).symm
  rw [dif_hom, e1, homogenise_vertexBoundary]

variable {s} in
theorem r1_cyc (hs : ∀ (γ : Γ) w, s (γ • w) = γ * s w) {j : ℕ} {c : (Fin j → Γ) → (X.stein (TrivialLevelCoefficients Λ ι K)).V}
    {e : AlexanderSpanierCochain₂ (X.Flag × Cos ι K) X.D Λ j} (h : R1 X s c e) :
    e ∈ invt Λ Γ j ∧ ∃ a ∈ invt Λ Γ (S := X.Lin × Cos ι K) (D := X.D) (j + 1),
      ∃ b ∈ invt Λ Γ (S := X.Pln × Cos ι K) (D := X.D) (j + 1), dif j e = bE X (j + 1) a b := by
  obtain ⟨Z, W, -, hW, rfl⟩ := h
  refine ⟨pmap_invt (eqm_sY hs) (hom_invt Z), _, pmap_invt (eqm_sY hs) (inl_invt X (hom_invt W)),
    _, pmap_invt (eqm_sY hs) (inr_invt X (hom_invt W)), ?_⟩
  rw [dif_pmap, dif_hom_eq_bE X hW, pmap_sY_bE]

variable {s} in
theorem r1_sub {j : ℕ} {c c' : (Fin j → Γ) → (X.stein (TrivialLevelCoefficients Λ ι K)).V} {e e' : AlexanderSpanierCochain₂ (X.Flag × Cos ι K) X.D Λ j}
    (h : R1 X s c e) (h' : R1 X s c' e') : R1 X s (c - c') (e - e') := by
  obtain ⟨Z, W, a1, a2, rfl⟩ := h
  obtain ⟨Z', W', b1, b2, rfl⟩ := h'
  refine ⟨Z - Z', W - W', fun g => ?_, fun g => ?_, ?_⟩
  · show prj Λ X (Z g - Z' g) = c g - c' g
    rw [map_sub, a1, b1]
  · show bV Λ X (W g - W' g) = _
    rw [map_sub, a2, b2, map_sub]
    rfl
  · rw [hom_sub, map_sub]

theorem pmap_mem_bnd_invt_of_eqm {S D₁ D₂ : Type} [MulAction Γ S] [MulAction Γ D₁] [MulAction Γ D₂] {u : S → D₂ → D₁}
    (hu : IsEquivariantFamily₂ Γ u) {q : ℕ} {f : AlexanderSpanierCochain₂ S D₁ Λ q} (hf : f ∈ coboundaryFamily₂ (invt Λ Γ) q) : pmap u q f ∈ coboundaryFamily₂ (invt Λ Γ) q := by
  cases q with
  | zero =>
    have h0 : f = 0 := hf
    rw [h0, map_zero]
    exact Submodule.zero_mem _
  | succ q =>
    obtain ⟨b, hb, rfl⟩ := hf
    exact ⟨pmap u q b, pmap_invt hu hb, dif_pmap u q b⟩

theorem bE_add_add {Dd : Type} (q : ℕ) (a a' : AlexanderSpanierCochain₂ (X.Lin × Cos ι K) Dd Λ q) (b b' : AlexanderSpanierCochain₂ (X.Pln × Cos ι K) Dd Λ q) :
    bE X q (a + a') (b + b') = bE X q a b + bE X q a' b' := by
  simp only [bE, map_add]
  abel

variable {s} in
theorem r1_inj (hs : ∀ (γ : Γ) w, s (γ • w) = γ * s w) (x₀ : X.D) {j : ℕ}
    {c : (Fin j → Γ) → (X.stein (TrivialLevelCoefficients Λ ι K)).V} {e : AlexanderSpanierCochain₂ (X.Flag × Cos ι K) X.D Λ j} (h : R1 X s c e)
    (ht : ∃ P ∈ coboundaryFamily₂ (invt Λ Γ (S := X.Flag × Cos ι K) (D := X.D)) j,
      ∃ a ∈ invt Λ Γ (S := X.Lin × Cos ι K) (D := X.D) j,
      ∃ b ∈ invt Λ Γ (S := X.Pln × Cos ι K) (D := X.D) j, e = P + bE X j a b) :
    IsCob (X.stein (TrivialLevelCoefficients Λ ι K)) j c := by
  obtain ⟨Z, W, h1, h2, rfl⟩ := h
  obtain ⟨P, hP, a, ha, b, hb, hab⟩ := ht
  obtain ⟨P', hP', A', hA', B', hB', hFe⟩ := exists_mem_coboundaries_of_homotopy X hs x₀ (hom_invt Z) (inl_invt X (hom_invt W))
    (inr_invt X (hom_invt W)) (dif_hom_eq_bE X h2)
  have hw : pmap (sectionCompOrbitMap s x₀) j (hom ι K Z) = pmap (orbitMapAtBasePoint x₀) j (pmap (sY s) j (hom ι K Z)) := rfl
  rw [hab, map_add, pmap_vY_bE] at hw
  have hQ : pmap (orbitMapAtBasePoint x₀) j P + P' ∈ coboundaryFamily₂ (invt Λ Γ (S := X.Flag × Cos ι K) (D := Γ)) j :=
    add_mem (pmap_mem_bnd_invt_of_eqm (eqm_vY x₀) hP) hP'
  have hF : hom ι K Z = (pmap (orbitMapAtBasePoint x₀) j P + P') +
      bE X j (pmap (orbitMapAtBasePoint x₀) j a + A') (pmap (orbitMapAtBasePoint x₀) j b + B') := by
    rw [bE_add_add]
    rw [hw] at hFe
    rw [hFe]
    abel
  generalize pmap (orbitMapAtBasePoint x₀) j P + P' = Q at hQ hF
  have hZ : ∀ g, c g = prj Λ X (dehom Q g) := by
    intro g
    rw [← h1, ← congrFun (dehom_hom Z) g, hF, dehom_add, dehomogenise_edgeBoundary, map_add, prj_bV_eq_zero, add_zero]
  cases j with
  | zero =>
    have h0 : Q = 0 := hQ
    show c = 0
    funext g
    rw [hZ, h0, dehom_zero, map_zero]
    rfl
  | succ q =>
    obtain ⟨Q', hQ', rfl⟩ := hQ
    refine ⟨fun g => prj Λ X (dehom Q' g), ?_⟩
    rw [d_prj]
    funext g
    rw [hZ, dehom_dif hQ']

end ArithmeticGroupCohomology.Dehomogenization
end
end
section
open Topology Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.Dehomogenization
open ArithmeticGroupCohomology.Top
open ArithmeticGroupCohomology.Top.ThinPartSurjectivity
variable {Γ 𝒢 Λ : Type} [Group Γ] [Group 𝒢] [CommRing Λ] {ι : Γ →* 𝒢} {K : Subgroup 𝒢} {n : ℕ}
variable (X : Geom ι K n)

theorem bE_sub_sub {Dd : Type} (q : ℕ) (a a' : AlexanderSpanierCochain₂ (X.Lin × Cos ι K) Dd Λ q) (b b' : AlexanderSpanierCochain₂ (X.Pln × Cos ι K) Dd Λ q) :
    bE X q (a - a') (b - b') = bE X q a b - bE X q a' b' := by
  simp only [bE, map_sub]
  abel

theorem edgeBoundary_add {Dd : Type} (q : ℕ) (a a' : AlexanderSpanierCochain₂ (X.Lin × Cos ι K) Dd Λ q) (b b' : AlexanderSpanierCochain₂ (X.Pln × Cos ι K) Dd Λ q) :
    bE X q (a + a') (b + b') = bE X q a b + bE X q a' b' := by
  simp only [bE, map_add]
  abel

theorem differential_edgeBoundary {Dd : Type} (q : ℕ) (a : AlexanderSpanierCochain₂ (X.Lin × Cos ι K) Dd Λ q) (b : AlexanderSpanierCochain₂ (X.Pln × Cos ι K) Dd Λ q) :
    dif q (bE X q a b) = bE X (q + 1) (dif q a) (dif q b) := by
  rw [bE, map_sub]
  rfl

theorem bE_pull_snd_eq_zero {Dd : Type} (q : ℕ) (f : AlexanderSpanierCochain₂ (Cos ι K) Dd Λ q) :
    bE X q (pull snd' q f) (pull snd' q f) = 0 := by
  funext p x
  exact sub_self _

theorem bE_mem_invt {q : ℕ} {a : AlexanderSpanierCochain₂ (X.Lin × Cos ι K) X.D Λ q} {b : AlexanderSpanierCochain₂ (X.Pln × Cos ι K) X.D Λ q}
    (ha : a ∈ invt Λ Γ q) (hb : b ∈ invt Λ Γ q) : bE X q a b ∈ invt Λ Γ q :=
  sub_mem (invt_pull _ (flL_smul X) ha) (invt_pull _ (flagToPlane_smul X) hb)

theorem conn_ker (hC : X.Conn) {Dd : Type} {q : ℕ} (α : AlexanderSpanierCochain₂ (X.Lin × Cos ι K) Dd Λ q)
    (β : AlexanderSpanierCochain₂ (X.Pln × Cos ι K) Dd Λ q) (h : bE X q α β = 0) :
    ∃ g : AlexanderSpanierCochain₂ (Cos ι K) Dd Λ q, α = pull snd' q g ∧ β = pull snd' q g := by
  obtain ⟨⟨l₀⟩, hc⟩ := hC
  refine ⟨fun σ x => α (l₀, σ) x, ?_⟩
  have key : ∀ σ x t, Sum.elim (fun l => α (l, σ) x = α (l₀, σ) x) (fun W => β (W, σ) x = α (l₀, σ) x) t := by
    intro σ x t
    refine hc (Sum.elim (fun l => α (l, σ) x = α (l₀, σ) x) (fun W => β (W, σ) x = α (l₀, σ) x)) ?_ (.inl l₀) t rfl
    intro l W hi
    have h1 : α (l, σ) x - β (W, σ) x = 0 := congrFun (congrFun h (⟨(l, W), hi⟩, σ)) x
    have h2 := sub_eq_zero.1 h1
    simp only [Sum.elim_inl, Sum.elim_inr, h2]
  refine ⟨?_, ?_⟩
  · funext p x
    exact key p.2 x (.inl p.1)
  · funext p x
    exact key p.2 x (.inr p.1)

theorem snd_inj (hL : Nonempty X.Lin) {q : ℕ} {f : AlexanderSpanierCochain₂ (Cos ι K) X.D Λ q}
    (h : pull (snd' (Y := X.Lin)) q f = 0) : f = 0 := by
  obtain ⟨l⟩ := hL
  funext σ x
  exact congrFun (congrFun h (l, σ)) x

theorem snd_refl (hL : Nonempty X.Lin) {q : ℕ} {f : AlexanderSpanierCochain₂ (Cos ι K) X.D Λ q}
    (h : pull (snd' (Y := X.Lin)) q f ∈ invt Λ Γ q) : f ∈ invt Λ Γ q := by
  obtain ⟨l⟩ := hL
  intro γ σ x
  exact h γ (l, σ) x

variable (ε : ℝ)

def R2 {j : ℕ} (e : AlexanderSpanierCochain₂ (X.Flag × Cos ι K) X.D Λ j) (g : AlexanderSpanierCochain₂ (Cos ι K) X.D Λ (j + 2)) : Prop :=
  ∃ (a₀ : AlexanderSpanierCochain₂ (X.Lin × Cos ι K) X.D Λ j) (b₀ : AlexanderSpanierCochain₂ (X.Pln × Cos ι K) X.D Λ j)
    (na : AlexanderSpanierCochain₂ (X.Lin × Cos ι K) X.D Λ (j + 1)) (nb : AlexanderSpanierCochain₂ (X.Pln × Cos ι K) X.D Λ (j + 1)),
    a₀ ∈ invt Λ Γ j ∧ b₀ ∈ invt Λ Γ j ∧ na ∈ neg Λ Γ (thinPartLines X ε) (j + 1) ∧ nb ∈ neg Λ Γ (thinPartPlanes X ε) (j + 1) ∧
    e - bE X j a₀ b₀ ∈ neg Λ Γ (thinPartFlags X ε) j ∧ dif j (e - bE X j a₀ b₀) = bE X (j + 1) na nb ∧
    g ∈ neg Λ Γ (thinPart X ε) (j + 2) ∧ dif (j + 1) na = pull snd' (j + 2) g ∧ dif (j + 1) nb = pull snd' (j + 2) g

variable {X ε}

theorem r2_exists (hm : MayerVietorisThinPart) (hε : 0 < ε) (hε1 : ε ≤ 1) (hC : X.Conn) {j : ℕ}
    {e : AlexanderSpanierCochain₂ (X.Flag × Cos ι K) X.D Λ j} (he : e ∈ invt Λ Γ j)
    {a : AlexanderSpanierCochain₂ (X.Lin × Cos ι K) X.D Λ (j + 1)} {b : AlexanderSpanierCochain₂ (X.Pln × Cos ι K) X.D Λ (j + 1)}
    (ha : a ∈ invt Λ Γ (j + 1)) (hb : b ∈ invt Λ Γ (j + 1)) (hd : dif j e = bE X (j + 1) a b) :
    ∃ g, R2 X ε e g ∧ dif (j + 2) g = 0 := by
  obtain ⟨-, -, -, -, mv1, mv2, mv3⟩ := hm Γ 𝒢 ι K n X Λ ε hε hε1
  obtain ⟨a₀, ha₀, b₀, hb₀, h3⟩ := mv3 j e he
  have hnB : e - bE X j a₀ b₀ ∈ neg Λ Γ (thinPartFlags X ε) j :=
    ⟨sub_mem he (bE_mem_invt X ha₀ hb₀), by rw [← neg_sub]; exact Submodule.neg_mem _ h3⟩
  have hd1 : dif j (e - bE X j a₀ b₀) = bE X (j + 1) (a - dif j a₀) (b - dif j b₀) := by
    rw [map_sub, hd, differential_edgeBoundary, bE_sub_sub]
  have hv1 : bE X (j + 1) (a - dif j a₀) (b - dif j b₀) ∈ van Λ (thinPartFlags X ε) (j + 1) :=
    hd1 ▸ ArithmeticGroupCohomology.CoboundaryZigzag.dif_van hnB.2
  obtain ⟨f, hf, h4, h5⟩ := mv2 (j + 1) _ (sub_mem ha (invt_dif ha₀)) _ (sub_mem hb (invt_dif hb₀)) hv1
  have hna : (a - dif j a₀) - pull snd' (j + 1) f ∈ neg Λ Γ (thinPartLines X ε) (j + 1) :=
    ⟨sub_mem (sub_mem ha (invt_dif ha₀)) (invt_pull _ (snd_eqv) hf), h4⟩
  have hnb : (b - dif j b₀) - pull snd' (j + 1) f ∈ neg Λ Γ (thinPartPlanes X ε) (j + 1) :=
    ⟨sub_mem (sub_mem hb (invt_dif hb₀)) (invt_pull _ (snd_eqv) hf), h5⟩
  have hbE : bE X (j + 1) ((a - dif j a₀) - pull snd' (j + 1) f) ((b - dif j b₀) - pull snd' (j + 1) f) =
      dif j (e - bE X j a₀ b₀) := by
    rw [bE_sub_sub, bE_pull_snd_eq_zero, sub_zero, hd1]
  have hz : bE X (j + 2) (dif (j + 1) ((a - dif j a₀) - pull snd' (j + 1) f))
      (dif (j + 1) ((b - dif j b₀) - pull snd' (j + 1) f)) = 0 := by
    rw [← differential_edgeBoundary, hbE]
    exact dif_dif' _ _
  obtain ⟨g, hg1, hg2⟩ := conn_ker X hC _ _ hz
  have hgi : g ∈ invt Λ Γ (j + 2) := snd_refl X hC.1 (hg1 ▸ invt_dif hna.1)
  have hgv : g ∈ van Λ (thinPart X ε) (j + 2) := (mv1 (j + 2) g hgi).2 (hg1 ▸ ArithmeticGroupCohomology.CoboundaryZigzag.dif_van hna.2)
  refine ⟨g, ⟨a₀, b₀, _, _, ha₀, hb₀, hna, hnb, hnB, hbE.symm, ⟨hgi, hgv⟩, hg1, hg2⟩, ?_⟩
  apply snd_inj X hC.1
  show dif (j + 2) (pull snd' (j + 2) g) = 0
  rw [← hg1]
  exact dif_dif' _ _

theorem r2_sub {j : ℕ} {e e' : AlexanderSpanierCochain₂ (X.Flag × Cos ι K) X.D Λ j} {g g' : AlexanderSpanierCochain₂ (Cos ι K) X.D Λ (j + 2)}
    (h : R2 X ε e g) (h' : R2 X ε e' g') : R2 X ε (e - e') (g - g') := by
  obtain ⟨a₀, b₀, na, nb, ha₀, hb₀, hna, hnb, hnB, hd, hg, h1, h2⟩ := h
  obtain ⟨a₀', b₀', na', nb', ha₀', hb₀', hna', hnb', hnB', hd', hg', h1', h2'⟩ := h'
  have he : (e - e') - bE X j (a₀ - a₀') (b₀ - b₀') = (e - bE X j a₀ b₀) - (e' - bE X j a₀' b₀') := by
    rw [bE_sub_sub]; abel
  refine ⟨a₀ - a₀', b₀ - b₀', na - na', nb - nb', sub_mem ha₀ ha₀', sub_mem hb₀ hb₀', sub_mem hna hna',
    sub_mem hnb hnb', ?_, ?_, sub_mem hg hg', ?_, ?_⟩
  · rw [he]; exact sub_mem hnB hnB'
  · rw [he, map_sub, hd, hd', bE_sub_sub]
  · rw [map_sub, h1, h1', map_sub]
  · rw [map_sub, h2, h2', map_sub]

theorem r2_inj (hm : MayerVietorisThinPart) (hε : 0 < ε) (hε1 : ε ≤ 1) {j : ℕ} {e : AlexanderSpanierCochain₂ (X.Flag × Cos ι K) X.D Λ j}
    {g : AlexanderSpanierCochain₂ (Cos ι K) X.D Λ (j + 2)} (h : R2 X ε e g) (hg : g ∈ coboundaryFamily₂ (neg Λ Γ (thinPart X ε)) (j + 2)) :
    ∃ P ∈ coboundaryFamily₂ (invt Λ Γ (S := X.Flag × Cos ι K) (D := X.D)) j,
      ∃ a ∈ invt Λ Γ (S := X.Lin × Cos ι K) (D := X.D) j,
      ∃ b ∈ invt Λ Γ (S := X.Pln × Cos ι K) (D := X.D) j, e = P + bE X j a b := by
  obtain ⟨-, mL, mP, mF, mv1, -, -⟩ := hm Γ 𝒢 ι K n X Λ ε hε hε1
  obtain ⟨a₀, b₀, na, nb, ha₀, hb₀, hna, hnb, hnB, hd, hgN, h1, h2⟩ := h
  obtain ⟨k, hk, rfl⟩ := Submodule.mem_map.1 hg
  have hkL : pull snd' (j + 1) k ∈ neg Λ Γ (thinPartLines X ε) (j + 1) :=
    ⟨invt_pull _ (snd_eqv) hk.1, (mv1 (j + 1) k hk.1).1 hk.2⟩
  have hkP : pull snd' (j + 1) k ∈ neg Λ Γ (thinPartPlanes X ε) (j + 1) :=
    ⟨invt_pull _ (snd_eqv) hk.1, van_pull snd' (mem_thinPart_of_mem_thinPartPlanes X ε) hk.2⟩
  have da : dif (j + 1) (na - pull snd' (j + 1) k) = 0 := by
    rw [map_sub, h1, sub_eq_zero]
    rfl
  have db : dif (j + 1) (nb - pull snd' (j + 1) k) = 0 := by
    rw [map_sub, h2, sub_eq_zero]
    rfl
  obtain ⟨α, hα, hα'⟩ := exists_dif_eq_of_isExactFamily mL (sub_mem hna hkL) da
  obtain ⟨β, hβ, hβ'⟩ := exists_dif_eq_of_isExactFamily mP (sub_mem hnb hkP) db
  have h5 : dif j (bE X j α β) = dif j (e - bE X j a₀ b₀) := by
    rw [differential_edgeBoundary, hα', hβ', bE_sub_sub, bE_pull_snd_eq_zero, sub_zero, hd]
  have hbF : bE X j α β ∈ neg Λ Γ (thinPartFlags X ε) j :=
    ⟨bE_mem_invt X hα.1 hβ.1, sub_mem (van_pull (flL X) (mem_thinPartLines_of_mem_thinPartFlags X ε) hα.2) (van_pull (flagToPlane X) (mem_thinPartPlanes_of_mem_thinPartFlags X ε) hβ.2)⟩
  have h6 : (e - bE X j a₀ b₀) - bE X j α β ∈ cyc (neg Λ Γ (thinPartFlags X ε)) j :=
    Submodule.mem_inf.2 ⟨sub_mem hnB hbF, LinearMap.mem_ker.2 (by rw [map_sub, h5, sub_self])⟩
  have h8 := CocompactCochainFiniteness.coboundaries_mono₂ (fun q => (inf_le_left : neg Λ Γ (thinPartFlags X ε) q ≤ invt Λ Γ q)) j (mF j h6)
  refine ⟨_, h8, a₀ + α, add_mem ha₀ hα.1, b₀ + β, add_mem hb₀ hβ.1, ?_⟩
  rw [edgeBoundary_add]
  abel

end ArithmeticGroupCohomology.Dehomogenization
end
end
section
open CategoryTheory groupCohomology
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.Dehomogenization
open ArithmeticGroupCohomology.Top
open ArithmeticGroupCohomology.InvariantCochainEquivariance

theorem fin_rep (hW : Wild) (hE : EpsSurj) {Γ 𝒢 : Type} [Group Γ] [Group 𝒢] (ι : Γ →* 𝒢) (K : Subgroup 𝒢)
    (n : ℕ) (X : Geom ι K n) (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] (q : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∃ F : Finset (AlexanderSpanierCochain₂ (Cos ι K) X.D Λ q), ∀ g ∈ cyc (neg Λ Γ (thinPart X ε)) q,
      ∃ f ∈ Submodule.span Λ (F : Set (AlexanderSpanierCochain₂ (Cos ι K) X.D Λ q)), g - f ∈ coboundaryFamily₂ (neg Λ Γ (thinPart X ε)) q := by
  obtain ⟨hNi, -, h3, h4⟩ := geometricDatumNice₂ Γ 𝒢 ι K n X
  obtain ⟨C₁, hC₁, hs₁⟩ := h4 1 one_pos
  obtain ⟨e⟩ := X.cell
  have : WeaklyLocallyCompactSpace X.D := e.isClosedEmbedding.weaklyLocallyCompactSpace
  obtain ⟨C', W, hC', hW', h1, h2⟩ := CocompactCochainFiniteness.exists_nbhd (Γ := Γ) hC₁
  obtain ⟨F, hF⟩ := hW _ _ Λ Γ n hNi C₁ C' W hC₁ hC' hW' h1 h2 q
  obtain ⟨ε, hε, hd⟩ := h3 C' hC'
  have hε' : 0 < min ε 1 := lt_min hε one_pos
  have hsub : thinPart X (min ε 1) ⊆ (sat Γ C')ᶜ := fun p hp hpc =>
    Set.eq_empty_iff_forall_notMem.1 hd p ⟨hpc, CocompactCochainFiniteness.setB_mono X (min_le_left _ _) hp⟩
  refine ⟨min ε 1, hε', min_le_right _ _, F, fun g hg => ?_⟩
  obtain ⟨c₁, hc₁, hd₁⟩ := hE Γ 𝒢 ι K n X Λ _ hε' (min_le_right _ _) q g hg
  obtain ⟨hp₁, hk₁⟩ := Submodule.mem_inf.1 hc₁
  have h5 := hF c₁ (Submodule.mem_inf.2 ⟨CocompactCochainFiniteness.neg_anti (Set.compl_subset_comm.1 hs₁) q hp₁, hk₁⟩)
  obtain ⟨f, hf, b, hb, hfb⟩ := Submodule.mem_sup.1 h5
  refine ⟨f, hf, ?_⟩
  have hb' := CocompactCochainFiniteness.coboundaries_mono₂ (fun q => CocompactCochainFiniteness.neg_anti (Λ := Λ) (Γ := Γ) hsub q) q hb
  have e2 : g - f = g - c₁ + b := by rw [← hfb]; abel
  rw [e2]
  exact add_mem hd₁ hb'

end ArithmeticGroupCohomology.Dehomogenization
namespace ArithmeticGroupCohomology
open ArithmeticGroupCohomology.Top ArithmeticGroupCohomology.Dehomogenization ArithmeticGroupCohomology.InvariantCochainEquivariance

theorem topSt_of (hm : MayerVietorisThinPart) (hW : Wild) (hE : EpsSurj) : TopSt := by
  intro Γ 𝒢 _ _ ι K n X Λ _ _ j hC
  obtain ⟨ε, hε, hε1, F, hF⟩ := fin_rep hW hE ι K n X Λ (j + 2)
  have hNi := (geometricDatumNice₂ Γ 𝒢 ι K n X).1
  obtain ⟨s, hs⟩ := exists_sec (Γ := Γ) (W := Cos ι K × X.D)
    (fun γ w h => hNi.free γ w.1 w.2 (congrArg Prod.fst h) (congrArg Prod.snd h))
  obtain ⟨e₀⟩ := X.cell
  have hx : ∀ x : groupCohomology (X.stein (TrivialLevelCoefficients Λ ι K)) j,
      ∃ (f : Submodule.span Λ (F : Set (AlexanderSpanierCochain₂ (Cos ι K) X.D Λ (j + 2))))
        (z : groupCohomology.cocycles (X.stein (TrivialLevelCoefficients Λ ι K)) j)
        (e : AlexanderSpanierCochain₂ (X.Flag × Cos ι K) X.D Λ j) (g : AlexanderSpanierCochain₂ (Cos ι K) X.D Λ (j + 2)),
        groupCohomology.π _ j z = x ∧ R1 X s (groupCohomology.iCocycles _ j z) e ∧ R2 X ε e g ∧
          g - f.1 ∈ coboundaryFamily₂ (neg Λ Γ (thinPart X ε)) (j + 2) := by
    intro x
    obtain ⟨z, rfl⟩ : ∃ z, groupCohomology.π (X.stein (TrivialLevelCoefficients Λ ι K)) j z = x :=
      groupCohomology_induction_on x fun z => ⟨z, rfl⟩
    obtain ⟨e, hRe⟩ := r1_exists X s (groupCohomology.iCocycles _ j z) (CocyclesAsFunctions.d_hom_iCocycles_eq_zero _ j z)
    obtain ⟨he, a, ha, b, hb, hd⟩ := r1_cyc X hs hRe
    obtain ⟨g, hRg, hdg⟩ := r2_exists hm hε hε1 hC he ha hb hd
    have hgN : g ∈ neg Λ Γ (thinPart X ε) (j + 2) := by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, h, _, _⟩ := hRg
      exact h
    obtain ⟨f, hf, hfb⟩ := hF g (Submodule.mem_inf.2 ⟨hgN, LinearMap.mem_ker.2 hdg⟩)
    exact ⟨⟨f, hf⟩, z, e, g, rfl, hRe, hRg, hfb⟩
  choose Φ z e g hz hR1 hR2 hb using hx
  have : Module.Finite Λ (Submodule.span Λ (F : Set (AlexanderSpanierCochain₂ (Cos ι K) X.D Λ (j + 2)))) :=
    Module.Finite.span_of_finite Λ F.finite_toSet
  have : Finite (Submodule.span Λ (F : Set (AlexanderSpanierCochain₂ (Cos ι K) X.D Λ (j + 2)))) := Module.finite_of_finite Λ
  refine Finite.of_injective Φ fun x x' hxx => ?_
  have h1 : g x - g x' ∈ coboundaryFamily₂ (neg Λ Γ (thinPart X ε)) (j + 2) := by
    have h := sub_mem (hb x) (hb x')
    rw [hxx, sub_sub_sub_cancel_right] at h
    exact h
  have h2 := r2_inj hm hε hε1 (r2_sub (hR2 x) (hR2 x')) h1
  have h3 := r1_inj X hs (e₀.symm 0) (r1_sub X (hR1 x) (hR1 x')) h2
  have h4 : groupCohomology.π (X.stein (TrivialLevelCoefficients Λ ι K)) j (z x - z x') = 0 :=
    CocyclesAsFunctions.pi_of_cob _ j _ (by rw [map_sub]; exact h3)
  rw [map_sub, hz, hz] at h4
  exact sub_eq_zero.1 h4

end ArithmeticGroupCohomology
end
end
section
namespace ArithmeticGroupCohomology
open ArithmeticGroupCohomology.Top

theorem topSt_of_wild (hW : Wild) : TopSt := topSt_of mvGeo hW epsSurj
end ArithmeticGroupCohomology
end
section
namespace ArithmeticGroupCohomology
open ArithmeticGroupCohomology.Top

theorem topSt : TopSt := topSt_of_wild (wild_of_box box)
end ArithmeticGroupCohomology
end
