import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.Residual.GroupRing
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.Signs.Gluing
noncomputable section
namespace ArtinSoluble.L.LagrangianBundles.Tr
open Charts Function Matrix Module LagrangianSigns
open ArtinSoluble.R.Setting (Layer)
variable {p : ℕ} [Fact p.Prime] {D : R.Setting p} {X : R.SliceRing p D.d} [X.Principal] {B : D.Layer} {Q Q' : Finset D.Probe} {S : Set (Place p)}
  {κ A : Type} [Field κ] [Algebra (Iwasawa X.Λbar D.Γ) κ] {F : Forms D κ} {L : D.Layer} {ι : Type} [Fintype ι] [DecidableEq ι]

variable (X κ) in
structure ArtinianLocalAlgebra where
  A : Type
  [ring : CommRing A] [loc : IsLocalRing A] [alg : Algebra κ A] [fin : Module.Finite κ A] [iw : Algebra (Iwasawa X.Λbar D.Γ) A]
  [tower : IsScalarTower (Iwasawa X.Λbar D.Γ) κ A]

attribute [instance] ArtinianLocalAlgebra.ring ArtinianLocalAlgebra.loc ArtinianLocalAlgebra.alg ArtinianLocalAlgebra.fin ArtinianLocalAlgebra.iw ArtinianLocalAlgebra.tower

def IsOdd [CommRing A] (η : B.Gal →* A) : Prop := ∀ g, g ^ 2 = 1 → η g = 1
theorem isOdd_one [CommRing A] : IsOdd (1 : B.Gal →* A) := fun _ _ => rfl

variable (F) in
def num [CommRing A] [Algebra κ A] (η : B.Gal →* A) (t : Bool) (J : Finset Q) : A := ∑ g, algebraMap κ A (F.blk B Q t J g) * η g

theorem map_num [CommRing A] [Algebra κ A] {A' : Type} [CommRing A'] [Algebra κ A'] (f : A →ₐ[κ] A') {η : B.Gal →* A} {η' : B.Gal →* A'}
    (h : ∀ g, f (η g) = η' g) (t) (J : Finset Q) : f (num F η t J) = num F η' t J := by simp [num, h]

variable (X F) in
structure Blocks where
  sp : ∀ {B : D.Layer} (A : ArtinianLocalAlgebra X κ), (B.Gal →* A.A) → Bool → Bool → ∀ Q : Finset D.Probe, Submodule A.A (Q ⊕ Q → A.A)
  frame : ∀ {B : D.Layer} {Q}, B.IsAnticyclotomic₂ → Suf X B Q → ∀ (A : ArtinianLocalAlgebra X κ) {η : B.Gal →* A.A}, IsOdd η → ∀ b t, ∃ (N : Matrix _ Q A.A) (u : _), colSpan N = sp A η b t Q ∧
    (∃ k, IsUnit (pluckerVector₂ N k)) ∧ ∀ J, pluckerVector₂ N (sel J) = u * num F (br _ B b * η) t J
  iso : ∀ {B : D.Layer} {Q}, B.IsAnticyclotomic₂ → Suf X B Q → ∀ (A : ArtinianLocalAlgebra X κ) {η : B.Gal →* A.A}, IsOdd η → ∀ b t, ∀ u ∈ sp A η b t Q, ∀ v ∈ sp A η b t Q, form id u v = 0
  res : ∀ {B : D.Layer} {Q}, B.IsAnticyclotomic₂ → Suf X B Q → ∀ (A : ArtinianLocalAlgebra X κ) {η : B.Gal →* A.A}, IsOdd η → ∀ b v (θ : A.A →ₗ[κ] κ),
    (∀ t, v ∈ sp A η b t Q → θ ∘ emb (br _ B b * η) v ∈ trueFlag X B Q κ true) ∧
    ((∀ t, v ∈ sp A η b t Q) → θ ∘ emb (br _ B b * η) v ∈ trueFlag X B Q κ false)
  drop : ∀ {B : D.Layer} {Q}, B.IsAnticyclotomic₂ → Suf X B Q → ∀ (A : ArtinianLocalAlgebra X κ) {η : B.Gal →* A.A}, IsOdd η → ∀ b t {Q'} (le : Q' ⊆ Q), ∀ v ∈ sp A η b t Q,
    (∀ q : Q, q.1 ∉ Q' → v (.inl q) = 0) → rs le v ∈ sp A η b t Q'
  map : ∀ {B : D.Layer} {Q}, B.IsAnticyclotomic₂ → Suf X B Q → ∀ (A : ArtinianLocalAlgebra X κ) {η : B.Gal →* A.A}, IsOdd η → ∀ b t {B'}, B ≤ B' → ∀ (A' : ArtinianLocalAlgebra X κ) {η' : B'.Gal →* A'.A}, IsOdd η' →
    ∀ f : A.A →ₐ[κ] A'.A, (∀ g, f (η (B.toGal g)) = η' (B'.toGal g)) → ∀ v ∈ sp A η b t Q, f ∘ v ∈ sp A' η' b t Q
  rank : ∀ {B Q}, Suf X B Q → finrank κ (trueFlag X B Q κ true) = Fintype.card (B.Places Q) + B.r ∧
    finrank κ (trueFlag X B Q κ true) + finrank κ (trueFlag X B Q κ false) = 2 * Fintype.card (B.Places Q)
  more : ∀ {B Q Q'}, Suf X B Q → Suf X B Q' → ∀ (le : Q' ⊆ Q) b t J, num F (br κ B b) t J ≠ 0 → num F (br κ B b) t (J.image (inc le)) ≠ 0
  lay : ∀ {B : D.Layer} {Q}, B.IsAnticyclotomic₂ → Suf X B Q → ∀ t m, Fintype.card B.Gal = 2 * m → ∃ β ≠ 0, ∀ x : Q → κ,
    ∑ J, F.lay B Q t J * ∏ z ∈ J, x z.1 = β * (∏ b, ∑ J, num F (br κ B b) t J * ∏ z ∈ J, x z) ^ m

theorem exists_isUnit_pluck_sel [CommRing A] [IsLocalRing A] {N : Matrix (ι ⊕ ι) ι A} (u : ∃ k, IsUnit (pluckerVector₂ N k))
    (iso : ∀ u ∈ colSpan N, ∀ v ∈ colSpan N, form id u v = 0) : ∃ J, IsUnit (pluckerVector₂ N (sel J)) :=
  have m a i : (fun k => cols (pluckerVector₂ N) a k i) ∈ colSpan N := by rw [cols_pluckerVector₂]; exact ⟨fun j => (N.submatrix a id).adjugate j i, rfl⟩
  u.elim fun _ => IsLagrangianPlucker.exists_isUnit (c := id) ⟨isPlucker_pluckerVector₂ _, fun _ => rfl, fun a i j => iso _ (m a i) _ (m a j), fun i => ⟨.refl _, rfl, by simp⟩⟩

theorem exists_slopes [Infinite κ] (P : ι → Prop) (d : Bool → Finset ι → κ) (h : ∀ b, ∃ J, d b J ≠ 0 ∧ ∀ q ∈ J, P q) :
    ∃ x : ι → κ, (∀ q, ¬ P q → x q = 0) ∧ ∀ b, ∑ J, d b J * ∏ z ∈ J, x z ≠ 0 := by
  classical
  by_contra! n
  let f b : MvPolynomial ι κ := ∑ J, .C (d b J) * ∏ z ∈ J, if P z then .X z else 0
  have ev b x : (f b).eval x = ∑ J, d b J * ∏ z ∈ J, if P z then x z else 0 := by simp [f, apply_ite (MvPolynomial.eval x)]
  obtain ⟨b, -, z⟩ := Finset.prod_eq_zero_iff.1 (show ∏ b, f b = 0 from MvPolynomial.funext fun x => by
    simp only [map_prod, ev, map_zero]
    exact (n _ fun q h => if_neg (t := x q) h).elim fun b h => Finset.prod_eq_zero (Finset.mem_univ b) h)
  obtain ⟨J, hJ⟩ := exists_minimal_of_wellFoundedLT _ (h b)
  have := ev b fun q => if q ∈ J then 1 else 0
  rw [z, Fintype.sum_eq_single J, Finset.prod_eq_one fun q m => by simp [m, hJ.1.2 q m]] at this
  · exact hJ.1.1 (by simpa using this.symm)
  · refine fun I ne => by_contra fun k => ?_
    have le : I ⊆ J := fun q m => by_contra fun l => right_ne_zero_of_mul k (Finset.prod_eq_zero m (by simp [l]))
    exact ne (hJ.eq_of_le ⟨left_ne_zero_of_mul k, fun q m => hJ.1.2 q (le m)⟩ le)

namespace Blocks
variable (H : Blocks X F) {t : Bool}

def Mem (t : Bool) (v : B.Places Q ⊕ B.Places Q → κ) : Prop := ∀ (A : ArtinianLocalAlgebra X κ) (η : B.Gal →* A.A), IsOdd η → ∀ b, proj (br _ B b * η) v ∈ H.sp A η b t Q

structure IsSelmerVectorPair (w : Pair (B.Places Q) κ) : Prop where
  vec : ∀ t, IsVec (w t)
  mem : ∀ {t v}, v ∈ space (w t) ↔ H.Mem t v
  inv : ∀ t (g : B.Gal) a, w t (two (galMulPlaces g) ∘ a ∘ galMulPlaces g⁻¹) = w t a
  scale : ∀ t x, phi (w t) (x ∘ Prod.fst) = ∑ J, F.lay B Q t J * ∏ z ∈ J, x z.1

variable (a : B.IsAnticyclotomic₂) (s : Suf X B Q)
include H a s

theorem frame' (A : ArtinianLocalAlgebra X κ) {η : B.Gal →* A.A} (o : IsOdd η) (b t) : ∃ (N : Matrix _ Q A.A) (u : _), colSpan N = H.sp A η b t Q ∧ IsUnit u ∧
    (∀ J, pluckerVector₂ N (sel J) = u * num F (br _ B b * η) t J) ∧ ∃ J : Finset Q, IsUnit (num F (br _ B b * η) t J) := by
  obtain ⟨N, u, e, k, h⟩ := H.frame a s A o b t
  obtain ⟨J, l⟩ := exists_isUnit_pluck_sel k (e ▸ H.iso a s A o b t)
  rw [h, IsUnit.mul_iff] at l
  exact ⟨N, u, e, l.1, h, J, l.2⟩

theorem num_ne (b t) : ∃ J : Finset Q, num F (br κ B b) t J ≠ 0 := by
  obtain ⟨-, -, -, -, -, J, h⟩ := H.frame' a s ⟨κ⟩ isOdd_one b t
  exact ⟨J, mul_one (br κ B b) ▸ h.ne_zero⟩

variable [CharP κ p] [Infinite κ] (gal : ∀ L : D.Layer, ∃ (k : ℕ) (σ : L.Gal), (∀ g, L.ωGal g = 1 → g ^ p ^ k = 1) ∧ σ ^ 2 = 1 ∧ L.ωGal σ = -1)
include gal

theorem taut : ∃ (A : ArtinianLocalAlgebra X κ) (η : B.Gal →* A.A) (χ : B.Gal →* Bool → A.A) (_ : Taut κ χ), IsOdd η ∧ (∀ g b, χ g b = br _ B b g * η g) ∧
    (∀ t v, H.Mem t v ↔ ∀ b, (proj χ v · b) ∈ H.sp A η b t Q) ∧ ∃ (m : ℕ) (π : A.A →ₐ[κ] κ), Fintype.card B.Gal = 2 * m ∧ (∀ g, π (η g) = 1) ∧
      ∀ a : Bool → A.A, Algebra.norm κ a = (∏ b, π (a b)) ^ m := by
  obtain ⟨k, σ, pow, -, e⟩ := gal B
  obtain ⟨A, _, _, _, _, η, χ, T, o, hχ, un, m, hm, n⟩ := exists_taut κ pow (by have := D.p_odd; grind) a.abelian.mul_comm
    fun u => (Int.units_eq_one_or u).elim (fun h => ⟨1, by simp [h]⟩) fun h => ⟨σ, h ▸ e⟩
  obtain ⟨π, hπ⟩ := un κ 1 isOdd_one
  let _ := ((algebraMap κ A).comp (algebraMap (Iwasawa X.Λbar D.Γ) κ)).toAlgebra
  have : IsScalarTower (Iwasawa X.Λbar D.Γ) κ A := .of_algebraMap_eq' rfl
  refine ⟨⟨A⟩, η, χ, T, o, hχ, fun t v => ⟨fun h b => ?_, fun h A' η' o' b => ?_⟩, m, π, hm, hπ, n π⟩
  · convert h ⟨A⟩ η o b using 2; simp [LagrangianSigns.proj_apply, hχ, br]
  · obtain ⟨f, hf⟩ := un _ η' o'
    convert H.map a s ⟨A⟩ o b t le_rfl A' o' f (fun _ => hf _) _ (h b) using 1; ext; simp [LagrangianSigns.proj_apply, hχ, br, hf]

theorem exists_sum_lay_mul_prod_ne_zero (t) (le : Q' ⊆ Q) (s' : Suf X B Q') : ∃ x : Q → κ, (∀ q, q.1 ∉ Q' → x q = 0) ∧ ∑ J, F.lay B Q t J * ∏ z ∈ J, x z.1 ≠ 0 := by
  obtain ⟨-, -, -, -, -, -, -, m, -, hm, -⟩ := H.taut a s gal
  obtain ⟨β, ne, e⟩ := H.lay a s t m hm
  obtain ⟨x, z, h⟩ := exists_slopes (fun q : Q => q.1 ∈ Q') (fun b => num F (br κ B b) t) fun b =>
    (H.num_ne a s' b t).elim fun J h => ⟨_, H.more s s' le b t J h, Finset.forall_mem_image.2 fun q _ => q.2⟩
  exact ⟨x, z, e x ▸ mul_ne_zero ne (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun b _ => h b))⟩

theorem exists_is : ∃ w : Pair (B.Places Q) κ, H.IsSelmerVectorPair w := by
  obtain ⟨A, η, χ, T, o, hχ, mem, m, π, hm, hπ, n⟩ := H.taut a s gal
  choose N u sp hu eq _ using H.frame' a s A o
  choose β ne e using fun t => H.lay a s t m hm
  choose M hM inv ph using fun t => T.exists_frame (of fun k j b => N b t k j)
  let w t := (β t / (∏ b, π (u b t)) ^ m) • pluckerVector₂ (M t)
  have sc t x : phi (w t) (x ∘ Prod.fst) = ∑ J, F.lay B Q t J * ∏ z ∈ J, x z.1 := by
    rw [phi_smul, ph, n, e, div_mul_eq_mul_div, mul_div_assoc, ← div_pow, ← Finset.prod_div_distrib]
    congr 3; funext b
    have k := congrFun (pluckerVector₂_map (Pi.evalRingHom (fun _ => A.A) b) (of fun k j b => N b t k j))
    change ∀ k, pluckerVector₂ (N b t) k = pluckerVector₂ (of fun k j b => N b t k j) k b at k
    rw [div_eq_iff ((hu b t).map π).ne_zero, mul_comm, Finset.mul_sum]
    simp [phi, ← k, eq, map_num π (η := br _ B b * η) (η' := br κ B b) (by simp [br, hπ]), mul_assoc]
  have vec t : IsVec (w t) := (H.exists_sum_lay_mul_prod_ne_zero a s gal t subset_rfl s).elim fun x h => isVec_of_phi ((isPlucker_pluckerVector₂ _).smul _) ((sc t x).trans_ne h.2)
  refine ⟨w, vec, fun {t v} => ?_, fun t g k => congrArg (_ * ·) (inv t g k), sc⟩
  rw [(vec t).space_eq rfl, hM, mem]
  simp only [← sp, colSpan, LinearMap.mem_range, mulVecLin_apply, funext_iff, mulVec, dotProduct, Finset.sum_apply]
  exact ⟨fun ⟨y, h⟩ b => ⟨(y · b), (h · b)⟩, fun h => ⟨fun j b => (h b).choose j, fun k b => (h b).choose_spec k⟩⟩

namespace IsSelmerVectorPair
variable {H} {w : Pair (B.Places Q) κ} (h : H.IsSelmerVectorPair w)
include h

theorem iso (t) : ∀ u ∈ space (w t), ∀ v ∈ space (w t), form (cPl B Q) u v = 0 := by
  obtain ⟨A, η, χ, T, o, -, mem, -⟩ := H.taut a s gal
  simp only [h.mem, mem]
  intro u hu v hv
  rw [cPl, show ⇑B.cGal = _ from funext a.cGal_eq, ← T.coord_form, show form id (proj χ u) (proj χ v) = 0 from
    funext fun b => (Finset.sum_apply ..).trans (H.iso a s A o b t _ (hu b) _ (hv b)), map_zero]

theorem flag_eq (b) : flag w b = trueFlag X B Q κ b := by
  obtain ⟨A, η, χ, T, o, hχ, mem, -⟩ := H.taut a s gal
  have key (W : Submodule κ (B.Places Q ⊕ B.Places Q → κ)) (v : _ → κ) (k : ∀ b (θ : A.A →ₗ[κ] κ), θ ∘ emb (br _ B b * η) (proj χ v · b) ∈ W) : v ∈ W := by
    rw [← T.coord_emb v]
    convert W.sum_mem (t := .univ) fun b _ => k b (T.b.coord 1 ∘ₗ LinearMap.single κ (fun _ => A.A) b) using 1
    ext z
    simp only [Finset.sum_apply, Function.comp_apply, LinearMap.comp_apply, ← map_sum, LinearMap.single_apply, Finset.univ_sum_single]
    refine congrArg _ (funext fun b => ?_); cases z <;> simp [hχ]
  have le : ∀ b, flag w b ≤ trueFlag X B Q κ b
    | true => by refine sup_le ?_ ?_ <;> exact fun v m => key _ v fun b θ => (H.res a s A o b _ θ).1 _ ((mem _ _).1 (h.mem.1 m) b)
    | false => fun v m => key _ v fun b θ => (H.res a s A o b _ θ).2 fun t => (mem _ _).1 (h.mem.1 (by cases t; exacts [m.2, m.1])) b
  refine Submodule.eq_of_le_of_finrank_le (le b) ?_
  have := Submodule.finrank_mono (le true); have := Submodule.finrank_mono (le false); have := (H.rank s).2; have := finrank_flag h.vec
  cases b <;> omega

theorem block (t) (C : Type) [CommRing C] (f : κ →+* C) (ν) : HasBlock 1 (F.blk B Q t) (space (w t)) f ν := fun v hv J J' => by
  obtain ⟨A, η, χ, T, o, hχ, mem, -⟩ := H.taut a s gal
  let _ := f.toAlgebra
  obtain ⟨φ, hφ⟩ := T.univ C ν
  have k b : ∃ c, ∀ J, pluckerVector₂ (mat χ v) (sel J) b = c * num F χ t J b := by
    obtain ⟨N, u, sp, -, eq, -⟩ := H.frame' a s A o b t
    choose y hy using fun j => sp.ge ((mem _ _).1 (h.mem.1 (hv j)) b)
    refine ⟨(of y)ᵀ.det * u, fun J => (congrFun (pluckerVector₂_map (Pi.evalRingHom (fun _ => A.A) b) _) _).symm.trans ?_⟩
    rw [show (mat χ v).map (Pi.evalRingHom (fun _ => A.A) b) = N * (of y)ᵀ from Matrix.ext fun k j => (congrFun (hy j) k).symm, pluckerVector₂_mul]
    simp [eq, num, hχ, mul_assoc]
  choose c hc using k
  have e J : pluckerVector₂ (.of fun k j => project f ν (v j) k) (sel J) = φ c * num F ν t J := by
    rw [← map_num φ hφ, ← map_mul, ← show pluckerVector₂ (mat χ v) (sel J) = c * num F χ t J from funext (hc · J)]
    refine .trans (congrArg (pluckerVector₂ · _) (Matrix.ext fun k j => ?_)) (congrFun (pluckerVector₂_map φ.toRingHom _) _)
    simp [LagrangianSigns.proj_apply, hφ]; rfl
  simp only [e, ← map_pow, pow_one_exp]
  exact mul_right_comm ..

theorem pull (le : B ≤ L) {w' : Pair (L.Places Q) κ} (h' : H.IsSelmerVectorPair w') {v} (hv : v ∈ space (w' t)) : v ∘ two (under le) ∈ space (w t) := by
  let β : LinearMap.BilinForm κ (B.Places Q ⊕ B.Places Q → κ) := (dotProductBilin κ κ).compl₂ (.funLeft κ κ fun k => (two (Prod.map id (·⁻¹)) k).swap)
  have fo {B : D.Layer} (a : B.IsAnticyclotomic₂) (u v : _ → κ) : form (cPl B Q) u v = ∑ k, u k * v (two (Prod.map id (·⁻¹)) k).swap := by
    simp only [form, Finset.sum_add_distrib, Fintype.sum_sum_type, cPl, show ⇑B.cGal = _ from funext a.cGal_eq]
    exact congrArg (_ + ·) (Fintype.sum_equiv ((Equiv.refl Q).prodCongr (.inv _)) _ _ (by simp))
  have hβ u v : β u v = _ := (fo a u v).symm
  have nd : β.Nondegenerate := .ofSeparatingLeft fun u z => dotProduct_eq_zero u fun y =>
    .trans (congrArg (u ⬝ᵥ ·) (by ext (⟨_, _⟩ | ⟨_, _⟩) <;> simp)) (z fun k => y (two (Prod.map id (·⁻¹)) k).swap)
  rw [Submodule.eq_of_le_of_finrank_le (S₁ := space (w t)) (S₂ := β.orthogonal (space (w t))) (fun v hv u hu => (hβ u v).trans (h.iso a s gal t u hu v hv))
    (by rw [β.finrank_orthogonal nd, (h.vec t).finrank_space]; simp)]
  intro u hu
  let u' (k : L.Places Q ⊕ L.Places Q) := ∑ g, if Layer.res le g = k.elim (·.2) (·.2) then u (two (·.1, g) k) else 0
  have sw {M : Type} [AddCommGroup M] [Module κ M] (k : Q ⊕ Q) (f : L.Gal → M) : ∑ g, u' (two (·, g) k) • f g = ∑ g, u (two (·, g) k) • f (Layer.res le g) := by
    simp only [u', Finset.sum_smul, ite_smul]; rw [Finset.sum_comm]
    cases k <;> exact Finset.sum_congr rfl fun g _ => (Fintype.sum_eq_single (Layer.res le g) fun _ n => (if_neg n.symm).trans (zero_smul ..)).trans (if_pos rfl)
  refine .trans ?_ (h'.iso (a.mono le) (s.of_le le) gal t u' (h'.mem.2 fun A η o b => ?_) v hv)
  · rw [hβ, fo a, fo (a.mono le)]
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type]
    refine (congrArg₂ _ (Finset.sum_congr rfl fun q _ => (sw (M := κ) (.inl q) _).trans ?_) (Finset.sum_congr rfl fun q _ => (sw (M := κ) (.inr q) _).trans ?_)).symm <;> simp
  · have o' : IsOdd (η.comp (Layer.res le)) := fun g e => o _ (by rw [← map_pow, e, map_one])
    convert H.map a s A o' b t le A o (.id _ _) (fun _ => rfl) _ (h.mem.1 hu A _ o' b) using 1
    ext k
    simp only [Function.comp_apply, AlgHom.id_apply, LagrangianSigns.proj_apply, mul_comm _ (algebraMap κ _ _), ← Algebra.smul_def]
    refine (sw k _).trans ?_
    cases b <;> simp

theorem eig (b t) : H.sp ⟨κ⟩ (1 : B.Gal →* κ) b t Q = (space (w t)).comap (emb (br κ B b)) := by
  obtain ⟨x, -, n⟩ := H.exists_sum_lay_mul_prod_ne_zero a s gal t subset_rfl s
  rw [← h.scale] at n
  choose v m e using fun j : Q => sl_surj (h.vec t) n fun z => if z.2 = 1 then if z.1 = j then 1 else 0 else 0
  have bas : Bas (space (w t)) x v := ⟨fun g u m => h.mem.2 fun A η o b => by rw [proj_tr]; exact Submodule.smul_mem _ _ (h.mem.1 m A η o b),
    sl_inj (h.vec t) (sl_surj (h.vec t) n), m, fun j q g => congrFun (e j) (q, g)⟩
  obtain ⟨N, -, sp, -⟩ := H.frame a s ⟨κ⟩ isOdd_one b t
  rw [← bas.eig]
  refine (Submodule.eq_of_le_of_finrank_le (K := κ) (S₁ := blk _ _) (Submodule.span_le.2 (Set.image_subset_iff.2 fun u m => ?_)) ?_).symm
  · exact mul_one (br κ B b) ▸ h.mem.1 m ⟨κ⟩ 1 isOdd_one b
  · rw [bas.finrank, ← sp]; exact N.rank_le_card_width

end IsSelmerVectorPair

omit a s in
theorem exists_true : ∃ w : Lifts D κ, ∀ {B : D.Layer} {Q}, B.IsAnticyclotomic₂ → Suf X B Q → H.IsSelmerVectorPair (w B Q) ∧ IsTrue X B Q F w := by
  have k (B : D.Layer) Q : ∃ w : Pair (B.Places Q) κ, (B.IsAnticyclotomic₂ → Suf X B Q → H.IsSelmerVectorPair w) ∧ ∀ t, w t ≠ 0 → H.IsSelmerVectorPair w := by
    by_cases h : B.IsAnticyclotomic₂ ∧ Suf X B Q
    exacts [(H.exists_is h.1 h.2 gal).imp (by tauto), ⟨0, by tauto, by simp⟩]
  choose w hw ne using k
  refine ⟨w, fun {B Q} a s => ?_⟩
  have h := hw B Q a s
  refine ⟨h, ⟨⟨fun t => (h.vec t).pluck, fun _ _ => rfl, by rw [h.flag_eq a s gal, (H.rank s).1]⟩, h.iso a s gal, h.inv,
    fun t L le _ v => h.pull a s gal le (hw L Q (a.mono le) (s.of_le le)), fun t Q' le n _ v m z => (ne B Q' t n).mem.2 fun A η o b => ?_,
    fun _ t => h.block a s gal t κ _⟩, h.flag_eq a s gal, h.block a s gal, fun t η => ?_, fun t _ => H.exists_sum_lay_mul_prod_ne_zero a s gal t, h.scale⟩
  · convert H.drop a s A o b t le _ (h.mem.1 m A η o b) (fun q n => by simp [LagrangianSigns.proj_apply, fun g => z (q, g) n]) using 1
    ext (k | k) <;> rfl
  · obtain ⟨k, -, pow, -⟩ := gal B
    obtain ⟨b, e⟩ := char_eq pow η
    simp only [e]; exact H.num_ne a s b t

end ArtinSoluble.L.LagrangianBundles.Tr.Blocks
