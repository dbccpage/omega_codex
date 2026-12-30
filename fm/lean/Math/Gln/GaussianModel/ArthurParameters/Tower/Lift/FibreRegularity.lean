import Gln.GaussianModel.ArthurParameters.Tower.Pushforward
import Gln.GaussianModel.Ramanujan.Pairing.TorsionFunctor.Main

namespace ArthurParameters.Tower

open CategoryTheory Limits Function RamanujanBound Variety TensorProduct Pairing Spectator Filter

noncomputable section

set_option linter.unusedSectionVars false

variable {k : Type} [Field k] {q : ℕ} {P : Variety k} {B : P.Params}

section

variable {G A σ A₀ σ₀ : Type} [AddCommGroup G] [DecidableEq G] [Ring A] [SetLike σ A] [AddSubgroupClass σ A] {𝒜 : G → σ} [GradedRing 𝒜]
  [Ring A₀] [SetLike σ₀ A₀] [AddSubgroupClass σ₀ A₀] {𝒜₀ : G → σ₀} [GradedRing 𝒜₀] {r : ℕ} {𝔸 : Axes 𝒜 r} {𝔸₀ : Axes 𝒜₀ r} [Algebra P.A A]

theorem nonempty_reduction (β : 𝔸.Base P) (ψ : A →+* A₀) (mem : ∀ g, ∀ x ∈ 𝒜 g, ψ x ∈ 𝒜₀ g) (h : 𝔸.h = 𝔸₀.h) (hx : ∀ i, ψ (𝔸.x i) = 𝔸₀.x i)
    (onto : ∀ {g y}, y ∈ 𝒜₀ g → ∃ x ∈ 𝒜 g, ψ x = y) (ker : ∀ {x}, ψ x = 0 → x ∈ B.ideal • (⊤ : Submodule P.A A)) (zero : ∀ v, ψ (algebraMap _ _ (B.eqn v)) = 0)
    (reg : P.RegularSeq A (B.forms.map Form.val)) (R : Type) [Ring R] : Nonempty (Reduction R B (⟨.id G, ψ, mem, h, hx⟩ : Axes.Hom 𝔸 𝔸₀)) := by
  let U := GrMod.restrictF (ModuleCat.{0} R) (.id G) ψ mem
  let T := β.times R (P.O.quot B.ideal)
  have ff : U.FullyFaithful := { preimage f := GrMod.homMk f.app fun a b _ h => by
                                   obtain ⟨x, m, rfl⟩ := onto h
                                   have e M : (U.obj M).act a b x = M.act a b (ψ x) := GrMod.restrict_act (.id G) ψ mem M m
                                   rw [← e, ← e]; exact f.comm a b x }
  have ess M : U.essImage (T.obj M) := by
    have kills := β.kills_times (V := P.O.quot B.ideal) (J := B.ideal) (fun _ m => Module.mem_annihilator.1 (Ideal.annihilator_quotient.ge m)) M
    have eq {x y} (e : ψ x = ψ y) a b : (T.obj M).act a b x = (T.obj M).act a b y := by
      rw [← sub_eq_zero, ← map_sub] at e ⊢
      ext m
      refine Axes.smul_of_eq_zero.1 (Submodule.smul_induction_on (p := fun x => x • Tot.of (T.obj M) a m = 0) (ker e) (fun s hs x _ => ?_) fun _ _ a b => by rw [add_smul, a, b, add_zero]) b
      rw [Algebra.smul_def, mul_smul]; exact kills s hs _
    choose! s hs e using @onto
    refine ⟨.mk' (T.obj M).obj (fun a b y _ => (T.obj M).act a b (@s (b - a) y)) (fun a b x y hx hy => ?_) (fun a h => ?_) fun a b c x y hx hy h => ?_,
      ⟨Axes.Hom.isoMk' (fun _ => .refl _) fun a b x h => (Category.comp_id _).trans (.trans ?_ (Category.id_comp _).symm)⟩⟩
    · exact (eq (by rw [ψ.map_add, e hx, e hy, e (add_mem hx hy)]) a b).trans (map_add _ (@s (b - a) x) (@s (b - a) y))
    · exact (eq ((e h).trans ψ.map_one.symm) a a).trans (GrMod.act_one ..)
    · exact (eq (by rw [ψ.map_mul, e hx, e hy, e h]) a c).trans (GrMod.act_comp _ (hs hx) c (@s (c - b) y)).symm
    · exact (GrMod.restrict_act (.id G) ψ mem _ h).trans ((GrMod.mk'_act (mem _ _ h)).trans (eq (e (mem _ _ h)) a b))
  have unit M : ∃ q : M ⟶ (β.times R (P.O.quot B.ideal)).obj M, ∀ t, β.el M _ (Tot.map q t) = t ⊗ₜ 1 := by
    obtain ⟨u, e⟩ : ∃ u : Tot M →ₗ[R] Tot M ⊗[P.A] P.O.quot B.ideal, ∀ t, u t = t ⊗ₜ 1 := ⟨⟨⟨(· ⊗ₜ 1), fun _ _ => add_tmul ..⟩, fun _ _ => rfl⟩, fun _ => rfl⟩
    replace e t : β.el M _ (((β.el M _).symm.toLinearMap ∘ₗ u) t) = t ⊗ₜ 1 := ((β.el M _).apply_symm_apply _).trans (e t)
    obtain ⟨q, h⟩ := Tot.exists_hom ((β.el M _).symm.toLinearMap ∘ₗ u) (fun x t => (β.el M _).injective (by rw [β.elementMap_smul, e, e]; rfl))
      fun a m => β.mem_range (by rw [e]; exact β.tmul_mem ⟨m, rfl⟩ ⟨1, P.one_mem, rfl⟩ (by simp))
    exact ⟨q, h ▸ e⟩
  choose q hq using unit
  have := ff.full
  have := ff.faithful
  obtain ⟨F, ⟨i⟩⟩ : ∃ F, Nonempty (F ⋙ U ≅ T) := ⟨_, ⟨Functor.essImage.liftFunctorCompIso T U ess⟩⟩
  have := Functor.additive_of_iso i.symm
  have := F.additive_of_comp_faithful U
  refine ⟨reg, zero, ff, F, fun M => q M ≫ i.inv.app M, fun {M N} f => ?_, fun M => ?_, fun M t => ?_⟩
  · have : f ≫ q N = q M ≫ (β.times R _).map f := β.hom_ext fun t => by rw [← Tot.map_map, ← Tot.map_map, β.elementMap_map, hq, hq]; rfl
    rw [reassoc_of% this, Category.assoc]; exact _ ≫= (i.inv.naturality f).symm
  · suffices Epi (q M) from epi_comp ..
    refine Tot.epi_of_surjective fun t => ?_
    obtain ⟨⟨s⟩, e⟩ := (tensorQuotEquivQuotSMul (Tot M) B.ideal).symm.surjective (β.el M _ t)
    exact ⟨s, (β.el M _).injective ((hq M s).trans e)⟩
  · rw [← Tot.map_map, map_eq_zero_iff _ (Tot.map_injective (i.inv.app M)), ← (β.el M _).map_eq_zero_iff, hq, ← Submodule.Quotient.mk_eq_zero]
    exact (tensorQuotEquivQuotSMul (Tot M) B.ideal).symm.map_eq_zero_iff (x := Submodule.Quotient.mk t)

end

variable (𝒜 : P.Alg) (𝔏 : (base k q).Alg) (c : Segre q P) (I : Ideal P.A) [P.Homog I]

instance : Algebra P.A (box 𝒜 𝔏).B := .compHom _ (P.fst (base k q)).ring

abbrev Segre.toBase : (c.big 𝒜 𝔏).Base P where
  deg := (P.fst _).deg
  injective _ _ := congrArg Prod.fst
  mem h := (box 𝒜 𝔏).algebraMap_mem ((P.fst _).map_mem h)
  irr i := (c.polarises.mem_radical (c.S.mem i)).imp fun n h => by
    rw [← map_pow, mul_pow, ← map_pow, map_mul, ← Algebra.smul_def]
    exact Submodule.smul_mem_smul (n := algebraMap _ (box 𝒜 𝔏).B (elementT P (c.label i) ^ n)) h trivial

abbrev Segre.cut : Segre q (P.cut I) := ⟨c.toCoords.cut I, c.label, fun i l => (c.cover i l).imp fun _ => .imp_left (congrArg (P.cutMap I).ring)⟩

def toCutAlg : 𝒜.B →ₐ[k] (cutAlg 𝒜 I).B := ⟨toCut 𝒜 I, fun x => by
  rw [IsScalarTower.algebraMap_apply k P.A 𝒜.B, IsScalarTower.algebraMap_apply k (P.cut I).A (cutAlg 𝒜 I).B]; exact toCut_algebraMap ..⟩

abbrev cutBox : (box 𝒜 𝔏).B →+* (box (cutAlg 𝒜 I) 𝔏).B := boxMap (toCutAlg 𝒜 I) (.id k 𝔏.B)

theorem cutBox_mul (x y) : cutBox 𝒜 𝔏 I (inl _ _ x * inr _ _ y) = inl _ 𝔏 (toCut 𝒜 I x) * inr _ _ y := by rw [map_mul, boxMap_inl, boxMap_inr]; rfl

theorem cutBox_fst (a : P.A) : cutBox 𝒜 𝔏 I (algebraMap _ _ ((P.fst (base k q)).ring a)) = algebraMap _ _ (((P.cut I).fst (base k q)).ring ((P.cutMap I).ring a)) := by
  rw [algebraMap_fst, algebraMap_fst, boxMap_inl]; exact congrArg _ (toCut_algebraMap ..)

abbrev Segre.cutHom : Axes.Hom (c.big 𝒜 𝔏) ((c.cut I).big (cutAlg 𝒜 I) 𝔏) :=
  ⟨.id (P.prod (base k q)).G, cutBox 𝒜 𝔏 I, fun g _ h => box_induction h (fun _ a _ b => by rw [cutBox_mul]; exact box_mem (𝒜 := cutAlg 𝒜 I) (𝔅 := 𝔏) (g := g) (toCut_mem a) b)
    fun _ _ a b => by rw [map_add]; exact add_mem a b, rfl, fun i => by
      refine (congrArg _ (map_mul ..)).trans ((map_mul ..).trans ((congrArg₂ _ (cutBox_fst ..) ?_).trans (map_mul ..).symm))
      rw [elementT, elementT, algebraMap_snd, algebraMap_snd, boxMap_inr]; rfl⟩

def boxEquiv : 𝒜.B ⊗[k] 𝔏.B ≃ₗ[P.A] (box 𝒜 𝔏).B :=
  { (isBox 𝒜 𝔏).equiv with
    map_smul' a x := by
      induction x using TensorProduct.inductionOn with
      | tmul x y => exact (isBox 𝒜 𝔏).smul_left a x y
      | add x y u v => exact (congrArg _ (smul_add a x y)).trans (((isBox 𝒜 𝔏).equiv.map_add ..).trans (congr($u + $v).trans (smul_add ..).symm)) }

theorem regularSeq_box {l} (h : P.RegularSeq 𝒜.B l) : P.RegularSeq (box 𝒜 𝔏).B l := fun x m =>
  let e := AlgebraTensorModule.cancelBaseChange k P.A P.A 𝒜.B 𝔏.B ≪≫ₗ boxEquiv 𝒜 𝔏
  let f := AlgebraTensorModule.rTensor P.A (P.A ⊗[k] 𝔏.B) (LocalizedModule.mkLinearMap x.ideal.primeCompl 𝒜.B) ∘ₗ e.symm.toLinearMap
  ((IsLocalizedModule.iso x.ideal.primeCompl f).isWeaklyRegular_congr l).2 (h x m).isWeaklyRegular_rTensor

variable {𝒜}

theorem Segre.nonempty_reduction (reg : P.RegularSeq 𝒜.B (B.forms.map Form.val)) (R : Type) [Ring R] : Nonempty (Reduction R B (c.cutHom 𝒜 𝔏 B.ideal)) := by
  refine Tower.nonempty_reduction (G := (P.prod (base k q)).G) (𝔸₀ := (c.cut B.ideal).big (cutAlg 𝒜 B.ideal) 𝔏) (c.toBase 𝒜 𝔏) _ (c.cutHom 𝒜 𝔏 B.ideal).mem rfl
    (c.cutHom 𝒜 𝔏 B.ideal).ring_x (fun {g _} h => ?_) (fun {x} z => ?_) (fun v => ?_) (regularSeq_box 𝒜 𝔏 reg) R
  · refine box_induction h (fun _ a y b => ?_) fun _ _ ⟨x, a, e⟩ ⟨y, b, e'⟩ => ⟨x + y, add_mem a b, by rw [map_add, e, e']⟩
    obtain ⟨x, m, rfl⟩ := exists_toCut a
    exact ⟨_, box_mem (g := g) m b, cutBox_mul ..⟩
  · obtain ⟨y, rfl⟩ := (rTensor_exact 𝔏.B (toCutAlg 𝒜 B.ideal).toLinearMap.exact_subtype_ker_map (toCut_surjective 𝒜 B.ideal) x).1 z
    change boxEquiv 𝒜 𝔏 (LinearMap.rTensor 𝔏.B _ y) ∈ _
    refine y.inductionOn (fun a b => ?_) fun _ _ a b => by rw [map_add, map_add]; exact add_mem a b
    exact Submodule.smul_top_le_comap_smul_top B.ideal ((boxEquiv 𝒜 𝔏).toLinearMap ∘ₗ (AlgebraTensorModule.mk k P.A 𝒜.B 𝔏.B).flip b) (toCut_eq_zero.1 a.2)
  · refine (cutBox_fst ..).trans ?_
    rw [show (P.cutMap B.ideal).ring (B.eqn v) = 0 from Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨v, rfl⟩), map_zero, map_zero]

variable (𝒜) in
def Acyclic (h : P.G) : Prop := ∀ᶠ n : ℕ in atTop, ∀ i, (𝒜.mod.H (i + 1)).deg (n • h) = ⊥

variable [P.Projective] {𝔏}

theorem Segre.regular (h : Acyclic 𝒜 c.S.deg) (h' : Acyclic 𝔏 (1 : ℤ)) : (c.big 𝒜 𝔏).Regular :=
  Axes.Over.regular (S := c.coords.S) (M := (box 𝒜 𝔏).mod) ⟨.refl _, fun _ _ => .rfl, fun _ _ => (Algebra.smul_def ..).symm⟩ c.coords.polarises <|
    (h.and h').mono fun _ h _ => (isBox 𝒜 𝔏).H_eq_bot.2 fun | _ + 1, _, _ => .inl (h.1 _) | 0, _ + 1, _ => .inr (h.2 _)

theorem acyclic_of_resolvable {h} (r : 𝒜.mod.Resolvable) (hh : P.Polarises h) : Acyclic 𝒜 h :=
  (eventually_H_of_resolvable r hh 0).mono fun n e => zero_add (n • h) ▸ e

theorem acyclic_cut {h} (r : 𝒜.mod.Resolvable) (hh : P.Polarises h) (reg : P.RegularSeq 𝒜.B (B.forms.map Form.val)) : Acyclic (cutAlg 𝒜 B.ideal) h := by
  let u : 𝒜.mod.modIdeal B.ideal →ₛₗ[(P.cutMap B.ideal).ring] (cutAlg 𝒜 B.ideal).mod := Submodule.liftQ _ (𝒜.toComap _) fun _ => toCut_eq_zero.2
  have inj : Injective u := (injective_iff_map_eq_zero _).2 (Quotient.ind fun _ z => (Submodule.Quotient.mk_eq_zero _).2 (toCut_eq_zero.1 z))
  filter_upwards [eventually_all.2 fun T : Finset _ => eventually_H_of_resolvable r hh (-∑ j ∈ T, (B.forms.get j).deg)] with n e i
  refine eq_bot_iff.2 fun x m => ?_
  obtain ⟨y, hy, rfl⟩ := ((P.cutMap B.ideal).mapH_bijOn Ideal.le_radical u (fun g => ⟨fun _ ⟨_, m, e⟩ => e ▸ toCut_mem m, inj.injOn,
    fun _ h => let ⟨x, m, h⟩ := exists_toCut h; ⟨_, ⟨x, m, rfl⟩, h⟩⟩) (i + 1) (n • h)).surjOn m
  refine (congrArg _ ((RegularSeq.H_modIdeal_eq_bot (M := 𝒜.mod) (s := B.forms.get) (List.ofFn_getElem_eq_map B.forms Form.val ▸ reg) ?_
    fun T => by rw [add_right_comm, sub_eq_neg_add]; exact e ..).le hy : y = 0)).trans (map_zero _)
  rw [ideal_eq_ofList, Set.range_comp' Form.val, Set.range_list_get]; simp [Ideal.ofList, Set.image]

end

end ArthurParameters.Tower
