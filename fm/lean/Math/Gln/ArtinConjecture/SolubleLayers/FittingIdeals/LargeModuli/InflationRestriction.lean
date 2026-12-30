import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.Defs
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Cochains.Continuity
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.LimitFields.Basic
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.ConditionAtP.FixedVectors
noncomputable section
namespace ArtinSoluble.R.Moduli
open Matrix
variable {p : ℕ} {K L : Subgroup (𝔾 p)} {A R ι : Type} [CommRing A] [CommRing R] [Algebra A R] [Fintype ι] [DecidableEq ι]
  (ρ : MatRep K ι R) (hL : IsGaloisExt K L)

def cj (g : K) : L →* L where
  toFun x := ⟨(g : 𝔾 p)⁻¹ * x * g, by simpa using hL.conj_mem _ (K.inv_mem g.2) x x.2⟩
  map_one' := by ext; simp
  map_mul' a b := by ext; simp [mul_assoc]

@[simp] theorem coe_conjugation (g : K) (x : L) : (cj hL g x : 𝔾 p) = (g : 𝔾 p)⁻¹ * x * g := rfl
theorem inclusion_conjugation (g : K) (x : L) : Subgroup.inclusion hL.le (cj hL g x) = g⁻¹ * Subgroup.inclusion hL.le x * g := rfl
theorem continuous_conjugation₂ (g : K) : Continuous (cj hL g) := Continuous.subtype_mk (by fun_prop) _

theorem mulVec_rep (a b : K) (v : ι → R) : ρ a *ᵥ ρ b *ᵥ v = ρ (a * b) *ᵥ v := by simp

def act : Representation R K (L → ι → R) where
  toFun g := LinearMap.pi fun x => (ρ g).mulVecLin ∘ₗ LinearMap.proj (cj hL g x)
  map_one' := LinearMap.ext fun h => funext fun x => by simp [show cj hL 1 x = x by ext; simp]
  map_mul' a b := LinearMap.ext fun h => funext fun x => by
    simp [show cj hL (a * b) x = cj hL b (cj hL a x) by ext; simp [mul_assoc]]

theorem act_apply (g : K) (h : L → ι → R) (x : L) : act ρ hL g h x = ρ g *ᵥ h (cj hL g x) := rfl

theorem act_cobd (g : K) (v : ι → R) : act ρ hL g (cobd (ρ.res hL.le).lin v) = cobd (ρ.res hL.le).lin (ρ g *ᵥ v) := by
  funext x
  simp only [act_apply, cobd_apply, MatRep.lin_apply, MatRep.pull_apply, inclusion_conjugation, mulVec_sub, mulVec_rep]
  group

theorem conj_cocycle {h : K → ι → R} (hm : ∀ a b, h (a * b) = h a + ρ a *ᵥ h b) (g x : K) :
    ρ g *ᵥ h (g⁻¹ * x * g) - h x = ρ x *ᵥ h g - h g := by
  have := hm g (g⁻¹ * x * g)
  rw [show g * (g⁻¹ * x * g) = x * g by group, hm x g] at this
  linear_combination -this

theorem act_inner {h : L → ι → R} (hm : ∀ a b, h (a * b) = h a + ρ.res hL.le a *ᵥ h b) (g : L) :
    act ρ hL (Subgroup.inclusion hL.le g) h - h = cobd (ρ.res hL.le).lin (h g) :=
  funext (conj_cocycle (ρ.res hL.le) hm g)

theorem act_res {h : K → ι → R} (hm : ∀ a b, h (a * b) = h a + ρ a *ᵥ h b) (g : K) :
    act ρ hL g (h ∘ Subgroup.inclusion hL.le) - h ∘ Subgroup.inclusion hL.le = cobd (ρ.res hL.le).lin (h g) :=
  funext fun x => conj_cocycle ρ hm g (Subgroup.inclusion hL.le x)

variable {S : Set (Place p)}

theorem act_mem (hS : IsStable K S) {h} (hh : h ∈ (ρ.res hL.le).cocycles A S) (g : K) :
    act ρ hL g h ∈ (ρ.res hL.le).cocycles A S := by
  refine ⟨fun a b => ?_, (hh.cont.comp (continuous_conjugation₂ hL g)).map ((ρ g).mulVecLin.restrictScalars A), ?_⟩
  · simp only [act_apply, map_mul (cj hL g), hh.mul, MatRep.lin_apply, MatRep.pull_apply, inclusion_conjugation, mulVec_add, mulVec_rep]
    group
  · rintro x ⟨w, hw, hx⟩
    rw [act_apply, hh.unr _ ⟨(g : 𝔾 p)⁻¹ • w, by rwa [hS.smul_mem_iff (K.inv_mem g.2)], by
      simpa [Place.mem_I_smul, mul_assoc] using hx⟩, mulVec_zero]

theorem res_mem (hle : L ≤ K) {h} (hh : h ∈ ρ.cocycles A S) : h ∘ Subgroup.inclusion hle ∈ (ρ.res hle).cocycles A S :=
  ⟨fun a b => hh.mul (Subgroup.inclusion hle a) (Subgroup.inclusion hle b), hh.cont.comp (continuous_inclusion hle),
    fun _ hx => hh.unr _ hx⟩

variable (h0 : Function.Injective (cobd (ρ.res hL.le).lin))
include h0

theorem cobd_of_res {h : K → ι → R} (hm : ∀ a b, h (a * b) = h a + ρ a *ᵥ h b)
    (hc : h ∘ Subgroup.inclusion hL.le ∈ LinearMap.range (cobd (ρ.res hL.le).lin)) : h ∈ LinearMap.range (cobd ρ.lin) := by
  obtain ⟨v, hv⟩ := hc
  refine ⟨v, funext fun g => h0 ?_⟩
  rw [← act_res ρ hL hm, ← hv, act_cobd, ← map_sub]; rfl

theorem exists_extension [CompactSpace K] (hρ : ρ.Cont A) (ho : IsOpen (L : Set (𝔾 p))) (hu : UnramOutside K L S)
    {h} (hh : h ∈ (ρ.res hL.le).cocycles A S) (hi : ∀ g, act ρ hL g h - h ∈ LinearMap.range (cobd (ρ.res hL.le).lin)) :
    ∃ v ∈ ρ.cocycles A S, v ∘ Subgroup.inclusion hL.le = h := by
  choose v hv using hi
  have hm : ∀ a b, v (a * b) = v a + ρ a *ᵥ v b := fun a b => h0 (by
    rw [map_add, ← act_cobd ρ hL, hv, hv, hv]; simp)
  have hr : ∀ x, v (Subgroup.inclusion hL.le x) = h x := fun x => h0 (by rw [hv, act_inner ρ hL hh.mul])
  refine ⟨v, ⟨hm, ?_, ?_⟩, funext hr⟩
  · have : DiscreteTopology (K ⧸ L.subgroupOf K) := QuotientGroup.discreteTopology (ho.preimage continuous_subtype_val)
    let t : K → K := fun g => (g : K ⧸ L.subgroupOf K).out
    have ht : IsLocallyConstant t :=
      ((IsLocallyConstant.iff_continuous _).2 (QuotientGroup.continuous_mk (N := L.subgroupOf K))).comp _
    let n : K → L := fun g => ⟨((t g)⁻¹ * g : K), (QuotientGroup.eq (s := L.subgroupOf K)).1 (QuotientGroup.out_eq' (g : K ⧸ L.subgroupOf K))⟩
    have hn : Continuous n := (continuous_subtype_val.comp (ht.continuous.inv.mul continuous_id)).subtype_mk _
    refine ((IsCont.of_isLocallyConstant (ht.comp v)).add (hρ.tensor ht.continuous (hh.cont.comp hn))).congr fun g => ?_
    rw [← hr]
    exact (hm (t g) ((t g)⁻¹ * g)).symm.trans (by simp)
  · rintro x ⟨w, hw, hx⟩
    exact (hr ⟨x, hu w hw ⟨hx, x.2⟩⟩).trans (hh.unr _ ⟨w, hw, hx⟩)

theorem descent [Fact p.Prime] [CharP R p] [CompactSpace K] (hρ : ρ.Cont A) (ho : IsOpen (L : Set (𝔾 p)))
    (hu : UnramOutside K L S) (hp : ∀ g ∈ K, ∃ n, g ^ p ^ n ∈ L) (C : Submodule R (L → ι → R))
    (hC : C ≤ (ρ.res hL.le).cocycles A S) (hs : ∀ g, ∀ h ∈ C, act ρ hL g h ∈ C)
    (hK : ∀ v ∈ ρ.cocycles A S, v ∘ Subgroup.inclusion hL.le ∈ C → v ∈ LinearMap.range (cobd ρ.lin)) :
    C ≤ LinearMap.range (cobd (ρ.res hL.le).lin) := by
  intro h hh
  by_contra hne
  letI := ZMod.algebra R p
  have : (L.subgroupOf K).Normal := ⟨fun x hx g => hL.conj_mem g g.2 x hx⟩
  have := (L.subgroupOf K).quotient_finite_of_isOpen (ho.preimage continuous_subtype_val)
  have : (L.subgroupOf K).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  let B := LinearMap.range (cobd (ρ.res hL.le).lin)
  let π := (act ρ hL).quotient B (by rintro g _ ⟨v, rfl⟩; exact ⟨_, (act_cobd ρ hL g v).symm⟩)
  obtain ⟨_, ⟨a, ha, rfl⟩, ha0, hfix⟩ := Local.exists_fixed (Local.toZModRepresentation p π) (L.subgroupOf K) (fun g => hp g g.2)
    ((C.map B.mkQ).restrictScalars (ZMod p)) (by rintro g _ ⟨a, ha, rfl⟩; exact ⟨_, hs g a ha, rfl⟩)
    (w := B.mkQ h) ⟨h, hh, rfl⟩ (fun e => hne ((Submodule.Quotient.mk_eq_zero B).1 e))
    (fun n hn => (Submodule.Quotient.eq B).2 ⟨_, (act_inner ρ hL (hC hh).mul ⟨n, hn⟩).symm⟩)
  obtain ⟨v, hv, rfl⟩ := exists_extension ρ hL h0 hρ ho hu (hC ha) fun g => (Submodule.Quotient.eq B).1 (hfix g)
  obtain ⟨x, rfl⟩ := hK v hv ha
  exact ha0 ((Submodule.Quotient.mk_eq_zero B).2 ⟨x, rfl⟩)

end ArtinSoluble.R.Moduli
