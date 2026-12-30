import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.ConvolutionData
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.ZetaCorrespondence
noncomputable section
open scoped Classical
open Matrix Function
set_option linter.unusedSectionVars false
namespace ArtinAllFields.Cx.Cv
open Ch Lc Ch.Cv
variable {p N : ℕ} [Fact p.Prime] {K R W W' Q : Type} [Field K] [NumberField K] [CommRing R] [AddCommGroup W] [Module R W] [AddCommGroup W'] [Module R W'] [Fintype Q]
  {X : Side p K} {S S' T : Set (Pl K)} {U U₁ U₂ : Subgroup (GA K N)} {π 𝒮 : Submodule R (GA K N → W)} {f : GA K N → W} {w : Q → R} {g : Q → GA K N}
  {χ : Kˣ →* R} {Ψ Ψ₂ : OrdinaryCoefficientSystem N K R W} {Ψ' : OrdinaryCoefficientSystem N K R W'} {Φ : Mat K N N → R} {la : (Af K)ˣ → R} {c : Ker N N K R}

variable (X N R T) in
structure SupportedCoefficientModule extends X.Coef N R T where
  o : Option (Set (Pos K))
  supp₀ : ∀ A₀ ∈ o, X.IsSupp T A₀

abbrev SupportedCoefficientModule.lv (C : SupportedCoefficientModule N R X T) (S : Set (Pl K)) (U : Subgroup (GA K N)) : OrdinaryCoefficientSystem N K R C.W := absoluteOrRelativeSystem X (coef S U C.π) C.o C.A

def Uniform (F F' : ∀ C : SupportedCoefficientModule N R X T, (C.lv S U₂).Ch →ₗ[R] (C.lv S U₁).Ch) : Prop := ∃ H : ∀ C : SupportedCoefficientModule N R X T, (C.lv S U₂).Ch →ₗ[R] (C.lv S U₁).Ch,
  (∀ (C C' : SupportedCoefficientModule N R X T) φ, C.o = none → (C.lv S U₂).IsMap (C'.lv S U₂) id id (locOp S φ) → (C.lv S U₁).IsMap (C'.lv S U₁) id id (locOp S φ) →
    H C' ∘ₗ (C.lv S U₂).map _ id (locOp S φ) = (C.lv S U₁).map _ id (locOp S φ) ∘ₗ H C) ∧ ∀ C, Deg 1 (H C) ∧ ∀ x, F C x - F' C x = d (H C x) + H C (d x)

theorem Uniform.htpy {F F' : ∀ C : SupportedCoefficientModule N R X T, (C.lv S U₂).Ch →ₗ[R] (C.lv S U₁).Ch} (h : Uniform F F') (C) : Htpy R 0 (F C) (F' C) :=
  h.elim fun H h => ⟨H C, h.2 C⟩

theorem Uniform.congr {F F' G G' : ∀ C : SupportedCoefficientModule N R X T, (C.lv S U₂).Ch →ₗ[R] (C.lv S U₁).Ch} (h : Uniform F F') (e : ∀ C, F C = G C) (e' : ∀ C, F' C = G' C) :
    Uniform G G' := funext e ▸ funext e' ▸ h

theorem Uniform.natHtpy {F F' : ∀ C : SupportedCoefficientModule N R X S, (C.lv S U₂).Ch →ₗ[R] (C.lv S U₁).Ch} (h : Uniform F F') :
    NatHtpy (Ψ₂ := fun C : X.Coef N R S => C.sys U₂) (Ψ₁ := (·.sys U₁)) (F ⟨·, none, by simp⟩) (F' ⟨·, none, by simp⟩) :=
  h.elim fun H h => ⟨(H ⟨·, none, by simp⟩), fun C C' φ => h.1 ⟨C, none, by simp⟩ ⟨C', none, by simp⟩ φ rfl, fun C => h.2 ⟨C, none, by simp⟩⟩

variable (c Ψ) in
def eta : List (FibreVertex₂ K N × SubspaceFlagVertex K N) → (Pt N N K → W) → Ψ.Ch := cup (dimX K N) (fun r => Ψ.of (r.map forget)) fun r => push c (r.map (Prod.map id id))

theorem map_eta {σ : Shape N N K R} (h : X.IsOver σ 𝒮 Ψ₂ (.id _) id Ψ) (hc : (X.site' σ).IsCochain c) {θ} (m : Ψ.IsMap Ψ' id id θ) (lin : LinOn 𝒮 θ) {r x}
    (hx : x ∈ (X.correspondenceSystemOf σ 𝒮 Ψ₂ (.id _) id Ψ).sub r) {x' : Pt N N K → W'} (e : ∀ a y, x' (a, y) = θ (fun a => x (a, y)) a) :
    Ψ.map Ψ' id θ (eta Ψ c r x) = eta Ψ' c r x' := by
  obtain ⟨s, mem⟩ := Tr.mem_testsOn_iff_isSch.1 hx.1
  simp only [eta, cup]
  obtain z | ⟨n, l⟩ := CapAux.faces (dimX K N) r
  · rw [z]; simp
  replace e : (fun y a => x' (a, y)) = fun y => θ fun a => x (a, y) := funext₂ fun _ _ => e _ _
  rw [m.map_of ((h.isCap hc).mem_take h.target hx n (List.Subset.refl _) l), List.map_id, Tr.push_eq hc s, Tr.push_eq hc (e ▸ s.comp θ lin.zero), e,
    integ_comp (hc.dist _ trivial) s θ lin.zero, s.integ_eq (hc.dist _ trivial).empty]
  replace mem : ∀ v ∈ s.finite.toFinset, v ∈ 𝒮 := by simpa
  rw [Ch.Pl.lin_sum lin fun v m => 𝒮.smul_mem _ (mem v m)]
  exact congrArg _ (Finset.sum_congr rfl fun v m => lin.smul _ v (mem v m))

variable [Algebra ℤ_[p] R]

theorem sum_zker_locOp (h : IsZData p S' χ U U₂ Φ la) (le : S ⊆ S') (off : ∀ i, part S (g i) = 1) {φ : _ → W'} (lin : LinOn (coef S U₂ π) (locOp S φ))
    (m : f ∈ coef S U₂ π) {π' : Submodule R _} (m' : locOp S φ f ∈ coef S U₂ π') (n : Q → ℤ) (a y) :
    ∑ i, w i • n i • X.zetaKernel S' U₂ Φ la (locOp S φ f) (a * g i, y) = φ fun b => ∑ i, w i • n i • X.zetaKernel S' U₂ Φ la f (a * part S b * g i, y) := by
  obtain no | ⟨k, hk⟩ := em' (∃ g, Tr.Rel S' y g)
  · simp only [Tr.zker_eq_zero_of_not_rel X no, smul_zero, Finset.sum_const_zero]; exact (congrFun lin.zero 1).symm
  obtain ⟨_, e⟩ := exists_coef (π := π) le h.lev.finite h.lv₂
  obtain ⟨_, e'⟩ := exists_coef (π := π') le h.lev.finite h.lv₂
  obtain ⟨ι, _, o, r⟩ := Tr.exists_reps₂ h.lv₂ (e.le m) (e'.le m')
  have this x : ∃ v : coef S U₂ π, ∀ b, v.1 (1 * part S b) = f (x * part S b) :=
    ⟨⟨_, Tr.carry_mem h.lv₂ m x 1⟩, by simp [Tr.carry, Tr.part_mem_off subset_rfl, part_part]⟩
  choose v hv using this
  have hv' x : lin.lm (v x) 1 = locOp S φ f x := congrArg φ (funext (hv x))
  trans lin.lm (∑ i, w i • n i • ∑ j, Tr.wt X S' Φ la (a * g i) y (mix S' (k * (a * g i), o j)) • v (mix S' (k * (a * g i), o j))) 1
  · simp only [map_zsmul, map_sum, map_smul, Pi.smul_apply, Finset.sum_apply, hv', Tr.zetaKernel_eq_sum X h (e'.le m') (r.mono (by simp)) hk]
  · refine congrArg φ (funext fun b => ?_)
    simp only [Submodule.coe_smul_of_tower, Submodule.coe_sum, Pi.smul_apply, Finset.sum_apply, hv, off_comm (off _),
      Tr.zker_mul_eq_sum_over_lattice X h (e.le m).2.1 (r.mono (by simp +contextual)) hk (Tr.part_mem_off le), part_part, Set.inter_eq_right.2 le]

theorem zlat_mul_part_mul (le : S ⊆ S') (j) (a b g : GA K N) (y) : X.zetaLattice S' U j (a * part S b * g, y) = X.zetaLattice S' U j (a * g, y) := by
  simp [Side.zetaLattice, part_part, (disjoint_compl_left.mono_right le).inter_eq]

variable [NeZero N]

variable (X S S' U U₁ U₂ w g Φ la c Ψ Ψ₂) in
def htp : Ψ₂.Ch →ₗ[R] Ψ.Ch := Ψ₂.desc fun s f => hco (fib K N N) (dimX K N) (X.fund N N) (X.zetaLattice S' U) (X.zetaLattice S U₁) w (mvP g) (eta Ψ c) s (X.zetaKernel S' U₂ Φ la f)

theorem uniform (h : X.IsGeneralZetaKernel S' T χ U U₂ Φ c la) (le : S ⊆ S') (k : ∀ C : SupportedCoefficientModule N R X T, IsOp X S T U U₁ C.π C.o C.A w g)
    (t : ∀ C : SupportedCoefficientModule N R X T, X.IsTr (X.zetaShape N S' T χ) (coef S U C.π) (C.lv S U₂) (.id _) id (X.zetaKernel S' U₂ Φ la) (X.zetaLattice S' U) (C.lv S U)) :
    Uniform (fun C : SupportedCoefficientModule N R X T => (C.lv S U).map (C.lv S U₁) id (opG w g) ∘ₗ X.zetaGen S' U U₂ Φ c la (C.lv S U₂) (C.lv S U))
      fun C => Sys.desc _ fun s f => X.transfer (dimX K N) c id (X.zetaLattice S U₁) (C.lv S U₁).of s (op w (mvP g) (X.zetaKernel S' U₂ Φ la f)) := by
  have fam := (X.isFund N N).1
  have D C := (k C).data h.lev.finite le (t C)
  have ov (C : SupportedCoefficientModule N R X T) : X.IsOver (X.zetaShape N S' T χ) (coef S U₁ C.π) (C.lv S U₂) (.id _) id (C.lv S U₁) := IsOp.isOver (t C).base (t C).act
  have co (C : SupportedCoefficientModule N R X T) : Sys.IsCo _ (eta (C.lv S U₁) c) := ((ov C).isCocycle h.ker).1.isCo (ov C).valid (ov C).target (Sys.isCo_of _)
  refine ⟨fun C => htp X S S' U U₁ U₂ w g _ _ Φ la c, fun C C' φ o m₂ m₁ => Sys.hom_ext fun s ne f m => ?_, fun C => ?_⟩
  · have m' := m₂.sub s ne f m
    have e U : (C.lv S U).sub s = coef S U C.π := by simp [absoluteOrRelativeSystem, o]
    rw [List.map_id] at m'
    simp only [LinearMap.comp_apply, htp]
    rw [m₂.map_of m, List.map_id, ((D C).isCo fam (co C)).desc_of m, ((D C').isCo fam (co C')).desc_of m']
    refine ((D C).natural fam (co C) _ _ m _ fun r n hx => map_eta (ov C) h.ker.1 m₁ (e _ ▸ m₁.lin s ne) hx fun a y => ?_).symm
    refine (sum_zker_locOp h.1 le (k C).off (e _ ▸ m₂.lin s ne) ((mem_absoluteOrRelativeSystem X).1 m).1 ((mem_absoluteOrRelativeSystem X).1 m').1 _ a y).trans (congrArg φ (funext fun b => ?_))
    have this j := zlat_mul_part_mul (X := X) (S := S) (U := U₁) subset_rfl j a b 1 y
    simp only [mul_one] at this
    simp only [mvP, zlat_mul_part_mul le, this]
  obtain ⟨dg, eq⟩ := (D C).homotopy fam (co C) (((ov C).isCocycle h.ker).isHom (ov C).valid (ov C).target)
  rw [add_neg_cancel, zero_add] at dg
  refine ⟨dg, fun x => ?_⟩
  induction x using Sys.Ch.ind with
  | add x y a b => simp only [map_add]; rw [add_sub_add_comm, add_add_add_comm]; exact congrArg₂ (· + ·) a b
  | of s f m =>
    refine .trans ?_ (eq s f m)
    unfold Side.zetaGen Side.zetaCo
    rw [LinearMap.comp_apply, ((t C).isCo h.ker.1 (Sys.isCo_of _)).desc_of m]
    simp only [Side.transfer_eq_pull]
    refine congrArg₂ (· - ·) ?_ (((D C).isCo_op fam (co C)).desc_of m)
    rw [(t C).pull.map_pull fam m _ fun r => ((((t C).isCap h.ker.1).isCo (t C).valid (t C).target (Sys.isCo_of _)).lin r).zero]
    exact (t C).pull.pull_congr fam m fun r _ _ x hx => map_eta (t C).1 h.ker.1 (k C).isMap ⟨by simp, by simp⟩ hx (op_eq x)

end ArtinAllFields.Cx.Cv
