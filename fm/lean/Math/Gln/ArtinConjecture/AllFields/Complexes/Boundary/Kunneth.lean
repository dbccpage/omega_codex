import Gln.ArtinConjecture.AllFields.Complexes.Boundary.LeviZeta
import Gln.ArtinConjecture.AllFields.Chains.CrossFundamentalFamily
import Gln.ArtinConjecture.AllFields.Chains.CrossCapProduct
noncomputable section
open scoped Classical TensorProduct
namespace ArtinAllFields.Bd.LeviKunneth
open Ch ArtinAllFields.Cx Shuffle Function
open Zeta (Hyp)
open Sys (IsCross IsPairing real)
open Box (firstComponents secondComponents)

section
variable {R G G' Γ Γ' I J I' J' A B C A' B' C' A₂ B₂ C₂ M ι : Type} [CommRing R] [Group G] [Group G'] [Group Γ] [Group Γ'] [Fintype ι]
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C] [AddCommGroup M] [Module R M] [DifferentialGrading M]
  [AddCommGroup A'] [Module R A'] [AddCommGroup B'] [Module R B'] [AddCommGroup C'] [Module R C']
  [AddCommGroup A₂] [Module R A₂] [AddCommGroup B₂] [Module R B₂] [AddCommGroup C₂] [Module R C₂]
  {Φ : Sys R (G × Γ) (I × J) A} {Ψ : Sys R Γ J B} {Θ : Sys R (G × Γ) (I × J) C} {μ : ι → B → A →ₗ[R] C}
  {Φ' : Sys R (G' × Γ') (I' × J') A'} {Ψ' : Sys R Γ' J' B'} {Θ' : Sys R (G' × Γ') (I' × J') C'} {μ' : ι → B' → A' →ₗ[R] C'}
  {Φ₂ : Sys R ((G × G') × Γ × Γ') ((I × I') × J × J') A₂} {Ψ₂ : Sys R (Γ × Γ') (J × J') B₂} {Θ₂ : Sys R ((G × G') × Γ × Γ') ((I × I') × J × J') C₂}
  {μ₂ : B₂ → A₂ →ₗ[R] C₂} {α : A →ₗ[R] A' →ₗ[R] A₂} {β : B →ₗ[R] B' →ₗ[R] B₂} {γ : C →ₗ[R] C' →ₗ[R] C₂} {W : Ψ₂.Ch →ₗ[R] Ψ.Ch ⊗[R] Ψ'.Ch} {g g' : ℕ}

theorem isCross_box {ρ : Representation R _ C₂} (v : Θ.Valid) (v' : Θ'.Valid) (hρ : ∀ δ a b, ρ δ (γ a b) = γ (Θ.ρ (firstComponents δ) a) (Θ'.ρ (secondComponents δ) b)) :
    IsCross Θ Θ' (Box.sys Θ Θ' γ ρ) Cross.mid Cross.mid γ :=
  ⟨v, v', Box.valid v v' hρ, fun _ _ => rfl, fun δ a b => (hρ (Cross.mid δ) a b).symm,
    fun r _ a i b j => Submodule.subset_span (by simp only [List.map_map]; exact ⟨a, i, b, j, rfl⟩),
    fun r _ a i b j z => Submodule.subset_span (by simp only [List.map_map]; exact ⟨a, i, b, j, z, rfl⟩)⟩

variable (β W) in
structure IsAlexanderWhitneyProduct : Prop where
  cross : IsCross Ψ Ψ' Ψ₂ id id β
  cst : ∀ s t, Ψ.sub s ≤ Ψ.sub t
  cst' : ∀ s t, Ψ'.sub s ≤ Ψ'.sub t
  sub : ∀ s, Ψ₂.sub s = .span R {x | ∃ a ∈ Ψ.sub [], ∃ b ∈ Ψ'.sub [], x = β a b}
  hom : IsHom 0 W
  of : ∀ r, ∀ a ∈ Ψ.sub [], ∀ b ∈ Ψ'.sub [], W (Ψ₂.of r (β a b)) = AlexanderWhitney (fun t u => Ψ.of (t.map Prod.fst) a ⊗ₜ Ψ'.of (u.map Prod.snd) b) r

variable (w : IsAlexanderWhitneyProduct β W) (x : IsCross Θ Θ' Θ₂ Cross.mid Cross.mid γ)
include w

theorem IsAlexanderWhitneyProduct.cap {q q' q₂ π π' π₂ c c' k} (h : Θ.IsCocycle Ψ q π g c) (h' : Θ'.IsCocycle Ψ' q' π' g' c') (h₂ : Θ₂.IsCocycle Ψ₂ q₂ π₂ (g + g') k) (even : Even g)
    (vx : ∀ i, π₂ (Cross.mid i) = (π i.1, π' i.2))
    (eq : ∀ {s s' a b}, a ∈ Θ.sub s → b ∈ Θ'.sub s' → ∀ t, k t (γ a b) = aw g' (fun t u => β (c (t.map firstComponents) a) (c' (u.map secondComponents) b)) t) :
    Htpy R (-g + -g') (W ∘ₗ Θ₂.cap Ψ₂ π₂ (g + g') k ∘ₗ x.map) (TensorProduct.map (Θ.cap Ψ π g c) (Θ'.cap Ψ' π' g' c')) := by
  obtain ⟨T, H, hT⟩ := CrossCap.exists_map h h' x.left x.right w.cross.left w.cross.right even
  refine .trans (.of_eq (Cross.ext _ T fun s s' a i b j => ?_)) H
  rw [hT s s' a i b j, LinearMap.comp_apply, LinearMap.comp_apply, x.map_of i j, map_eilenbergZilber₂, map_eilenbergZilber₂]
  refine eilenbergZilber_congr₂ fun r n _ p q => ?_
  replace i := x.left.sub_anti (by simpa) (fun i => (p i).1) i
  replace j := x.right.sub_anti (by simpa) (fun i => (q i).1) j
  rw [h₂.cap_of x.valid w.cross.valid (x.sub r n a i b j), eq i j]
  simp only [aw, List.length_map, ← List.map_take, ← List.map_drop, List.map_map, show firstComponents ∘ Cross.mid = (Prod.fst : (I × J) × I' × J' → _) from rfl,
    show secondComponents ∘ Cross.mid = (Prod.snd : (I × J) × I' × J' → _) from rfl, List.length_take, List.length_drop, List.take_take, List.drop_drop, List.drop_take,
    min_eq_left (Nat.sub_le _ _)]
  rw [show r.length - g' - g = r.length - (g + g') by omega]
  by_cases z : r.length - (g + g') = 0; simp [z, AlexanderWhitney]
  rw [w.of _ _ (w.cst _ _ (h.sub _ _ (List.map_subset _ (List.Subset.trans (List.take_subset _ _) (List.drop_subset _ _))) (by simp; omega) a i))
    _ (w.cst' _ _ (h'.sub _ _ (List.map_subset _ (List.drop_subset _ _)) (by simp; omega) b j)), AW_list_map]
  refine CrossCap.AW_congr_of_forall_eq fun t u => ?_
  simp only [List.map_map, comp_def, vx]
  congr 5 <;> first | omega | (congr 1; omega)

theorem IsAlexanderWhitneyProduct.kunneth {a : IsCross Φ Φ' Φ₂ Cross.mid Cross.mid α} {F F'} (l : Φ.IsUnitLift Ψ.act id g F) (l' : Φ'.IsUnitLift Ψ'.act id g' F') (even : Even g)
    (p : ∀ i, IsPairing Φ Ψ Θ (μ i)) (p' : ∀ i, IsPairing Φ' Ψ' Θ' (μ' i)) (p₂ : IsPairing Φ₂ Ψ₂ Θ₂ μ₂) (nl : ∀ s, Ψ₂.null s ≤ Ψ₂.null (Cross.rect s))
    {P : Ψ₂.Ch →ₗ[R] Θ₂.Ch} (H : Htpy R (g + g') (real Φ₂ Ψ₂ Θ₂ μ₂ (a.lift F F')) P) {K : Θ₂.Ch →ₗ[R] Ψ₂.Ch} {c : Θ.Ch →ₗ[R] Ψ.Ch} {c' : Θ'.Ch →ₗ[R] Ψ'.Ch}
    (H' : Htpy R (-g + -g') (W ∘ₗ K ∘ₗ x.map) (TensorProduct.map c c')) (hK : IsHom (-(g + g' : ℕ)) K)
    (co : ∀ {f f'}, f ∈ Ψ.sub [] → f' ∈ Ψ'.sub [] → ∀ y y', μ₂ (β f f') (α y y') = ∑ i, γ (μ i f y) (μ' i f' y')) :
    Htpy R 0 (W ∘ (K ∘ₗ P)) (⇑(∑ i, TensorProduct.map (c ∘ₗ Sys.pairing Φ Ψ Θ (μ i) F) (c' ∘ₗ Sys.pairing Φ' Ψ' Θ' (μ' i) F')) ∘ W) := by
  have cst (s t) : Ψ₂.sub s ≤ Ψ₂.sub t := by rw [w.sub, w.sub]
  have ev : Even (g : ℤ) := by simpa
  have l₂ := a.isUnitLift l l' ev
  rw [show (fun δ : Γ × Γ' => Prod.map (Ψ.act δ.1) (Ψ'.act δ.2)) = Ψ₂.act from funext₂ w.cross.act] at l₂
  let T (i) := TensorProduct.map (real Φ Ψ Θ (μ i) F) (real Φ' Ψ' Θ' (μ' i) F')
  have e : real Φ₂ Ψ₂ Θ₂ μ₂ (a.lift F F') = (∑ i, x.map ∘ₗ T i) ∘ₗ W := Sys.hom_ext fun s _ b m => by
    refine Box.span_mem (T := LinearMap.eqLocus _ _) (Ψ₂.isCo_of.lin s) ((w.sub s).le m) (w.sub s).ge fun b k => ?_
    have m := (w.sub s).ge (Submodule.subset_span k)
    obtain ⟨f, i, f', j, rfl⟩ := k
    rw [LinearMap.mem_eqLocus, real, (p₂.isCo_real cst nl l₂.1).desc_of m, LinearMap.comp_apply, w.of s f i f' j, IsCross.lift, Cross.map_alexanderWhitney, Cross.map_alexanderWhitney]
    have n (k) := (p k).isMap_const w.cst i
    have n' (k) := (p' k).isMap_const w.cst' j
    refine CrossCap.AW_congr_of_forall_eq fun t u => (Cross.ext (_ ∘ₗ a.cover.map) (∑ k, x.map ∘ₗ TensorProduct.map (Φ.cover.map Θ id (μ k f)) (Φ'.cover.map Θ' id (μ' k f')))
      (fun r r' y my y' my' => ?_) _).trans ?_ <;> simp only [LinearMap.sum_apply, LinearMap.comp_apply, TensorProduct.map_tmul, T]
    · by_cases z : r = []; simp [z]
      by_cases z' : r' = []; simp [z']
      have s (k) := r.map_id ▸ (n k).sub r z y my
      have s' (k) := r'.map_id ▸ (n' k).sub r' z' y' my'
      simp only [(n _).map_of my, (n' _).map_of my', List.map_id, x.map_of (s _) (s' _), a.cover.map_of my my', map_eilenbergZilber₂]
      rw [a.cover.congr fun _ k => (p₂.isMap_const cst m).map_of (k my my').1]
      simp only [List.map_id, co i j]
      rw [x.congr fun _ k => Pl.lin_sum (Θ₂.isCo_of.lin _) fun i _ => (k (s i) (s' i)).1]
      obtain ⟨z, -, e⟩ := exists_finsupp_eilenbergZilber_eq_sum r r'
      simp only [e, Finsupp.sum, Finset.smul_sum]; exact Finset.sum_comm
    · simp only [real, ((p _).isCo_real w.cst (fun _ => le_rfl) l.1).desc_of (w.cst _ _ i), ((p' _).isCo_real w.cst' (fun _ => le_rfl) l'.1).desc_of (w.cst' _ _ j)]
  refine (((H.symm.left hK).left w.hom).cast (by omega)).trans (((Htpy.sum (s := .univ) fun i _ => (H'.right (Cross.isHom_map w.cross.left.isDifferentialGraded₂ w.cross.right.isDifferentialGraded₂
    x.left.isDifferentialGraded₂ x.right.isDifferentialGraded₂ ((p i).isHom_real w.cst l) ((p' i).isHom_real w.cst' l') ev)).right w.hom).cast (by omega)).congr fun y => ?_)
  simp [e, T, (p _).pairing_eq w.cst l.1, (p' _).pairing_eq w.cst' l'.1, TensorProduct.map_comp]

end

variable {p n : ℕ} [Fact p.Prime] [NeZero n] {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] {X : Side p K} {S S' : Set (Pl K)}
  {H : Hyp n R X S} {χ : (Af K)ˣ →* Rˣ}

theorem isAW_box_toTens (h : Ok H χ S') : IsAlexanderWhitneyProduct (End.box R H.W _ _) (toTens H χ) := by
  obtain ⟨v, a, e⟩ := h.step.kunneth
  have m : (LeviSystem H χ).IsMap (X.leviSys S H.π χ H.𝓘) id id id := ⟨fun _ _ => rfl, fun _ _ => ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ _ _ _ => rfl,
    fun _ _ _ => Submodule.mem_sup_left, fun _ _ _ _ m => by rwa [List.map_id]⟩
  refine ⟨isCross H χ, fun _ _ => le_rfl, fun _ _ => le_rfl, fun _ => rfl, e.1.comp (m.isHom (valid H χ) v), fun r f i g j => ?_⟩
  rw [toTens, LinearMap.comp_apply, m.map_of (a := End.box R H.W _ _ f g) (Submodule.subset_span ⟨f, i, g, j, rfl⟩), List.map_id, End.alexanderWhitney_eq_sum₂]
  exact a r f i g j

variable (n X) in
theorem exists_fund : ∃ f : LeviFamily₂ n K, IsLFund X f ∧ ∀ a, f [a] = CrossFund.cr (X.fund n n [a.1]) (X.fund 1 1 [a.2]) :=
  CrossFund.exists_fund (leviAct X) (α := X.latAct) (α' := X.latAct) (fun _ _ => rfl) (X.isFund n n) (X.isFund 1 1)

theorem kunneth {f : LeviFamily₂ n K} (hf : IsLFund X f) (eq : ∀ a, f [a] = CrossFund.cr (X.fund n n [a.1]) (X.fund 1 1 [a.2])) (h : Ok H χ S') {c₁ c₂} (h₁ : X.IsKernel c₁)
    (h₂ : X.IsKernel c₂) {ι : Type} [Fintype ι] {la₁ la₂ : ι → (Af K)ˣ → R} (hl : ∀ i, IsClassFn S' (la₁ i) ∧ IsClassFn S' (la₂ i)) :
    Htpy R 0 (toTens H χ ∘ leviZeta X S' _ _ f (prodKer c₁ c₂) fun x y => ∑ i, la₁ i x * la₂ i y)
      (⇑(∑ i, TensorProduct.map (X.zeta S' c₁ (la₁ i) H.low) (X.zeta S' c₂ (la₂ i) (X.one S χ))) ∘ toTens H χ) := by
  have b := isCross H χ
  have even : Even (dimX K n) := (X.even_deg.mul_right n).mul_right n
  have z₁ (i) := Side.isStdZ h.lev h.step.nil h₁ (hl i).1
  have z₂ (i) := Side.isStdZ h.lev h.step.nil h₂ (hl i).2
  have su : X.IsSupp S' .univ := fun _ _ _ _ => trivial
  have nl (s) : (LeviSystem H χ).null s ≤ (LeviSystem H χ).null (Cross.rect s) :=
    fun k m a l => m a fun F sh => l F (List.forall_mem_map.2 fun j r => sh _ (Cross.mem_rect.1 r).1)
  have x := isCross_box (X.correspondenceSystem_valid b.left) (X.correspondenceSystem_valid b.right) rep_boxProduct
  have c := isCocycle H χ h₁ h₂
  have P := isPairing h hl h₁ h₂
  have A := CrossFund.htpy (leviAct X) _ (ZetaPairing.scal n X S') (ZetaPairing.scal 1 X S') (X.isFund n n) (X.isFund 1 1) even hf eq b (ZetaPairing.framed X) (ZetaPairing.framed X) (framed H χ) P
    (fun _ _ => le_rfl) nl
  have B := (isAW_box_toTens h).cap (g := dimX K n) (g' := dimX K 1) x (X.isCocycle_push b.left h₁) (X.isCocycle_push b.right h₂) c even (fun _ => rfl) (push_boxProduct₂ h₁ h₂)
  have C := (isAW_box_toTens h).kunneth x (CrossFund.unitLift (ZetaPairing.scal n X S') (X.isFund n n) (ZetaPairing.framed X)) (CrossFund.unitLift (ZetaPairing.scal 1 X S') (X.isFund 1 1) (ZetaPairing.framed X)) even
    (fun i => ZetaPairing.isPairing _ (z₁ i) h.le (isSupp h)) (fun i => ZetaPairing.isPairing _ (z₂ i) h.le su) P nl A B (c.isHom x.valid b.valid) (pair_box h)
  rw [zeta_eq h hl h₁ h₂ hf, Finset.sum_congr rfl fun i _ => by rw [ZetaPairing.zeta_eq _ (z₁ i) h.le (isSupp h), ZetaPairing.zeta_eq _ (z₂ i) h.le su]]
  exact C

end ArtinAllFields.Bd.LeviKunneth
