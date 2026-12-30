import Gln.GaussianModel.AllRanks.MirrorAutomorphism.MatricesAwayFromPrime
import Gln.GaussianModel.AllRanks.MirrorAutomorphism.ResiduePrimeFieldModels
import Gln.GaussianModel.AllRanks.ShtukaField.Defs

namespace Grand
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms.Planes Filter Topology 𝔸 Matrix Far Mirror
open GaussianFoundations.Integers (constants)
noncomputable section

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {n : ℕ} {p : Nat.Primes} {ι : Type} [Finite ι]

section
variable {I : Type} (𝒰 : Ultrafilter I) {E : I → Lin} [∀ i, Tensor (E i)] {σ A : Type} [Fintype σ] [Countable A]

theorem tendsto_solutionCount_ulim (f : σ → A) (C : ∀ i, (E i).Sub σ) (K : ∀ i, σ → (E i).Sub Unit) [HasLim C] [∀ s, HasLim (K · s)] :
    Tendsto (fun i => solCount f (C i) (K i)) 𝒰 (𝓝 (solCount f (ulim 𝒰 C) fun s => ulim 𝒰 (K · s))) := by
  obtain ⟨S, c, o⟩ := HasLim.exists_on C
  choose T d k using fun s => HasLim.exists_on (K · s)
  obtain ⟨g, a, e⟩ := ((eventually_isFresh (c.union (Set.countable_iUnion d))).and (eventually_solCount f (ulim 𝒰 C) fun s => ulim 𝒰 (K · s))).exists
  have k i s := On.image (On.inr (S := S) (On.mono (k s i) (Set.subset_iUnion T s))) (g (f s))
  have r i : solCount f (C i) (K i) = rk (spread f (K i) g ⊓ C i) := (solCount_perm ..).symm.trans
    (Placed.solCount_eq ⟨fun s => On.mono (k i s) (a.disjoint _).subset_compl_left, fun n => On.indep (k i _) (k i _) (a.pairwise n)⟩ (On.inl (o i)))
  simp only [r, ← e, spread, directSumSub₂]
  simpa using tendsto_rk_ultralimit 𝒰 fun i => (Lin.Sub.pi fun s => perm (g (f s)) (K i s)).reindex (Equiv.prodPUnit σ) ⊓ C i

end

namespace Residue
variable (𝕜 : Residue W p) (g : GL (Fin n) 𝔸) (α : Fin n → ℤ) {s : ℝ}

variable (W) in
theorem exists_frames : ∃ S : Set Site, S.Countable ∧ ∀ (p) (𝕜 : Residue W p), ∃ Λ : 𝕜.ordinary.Levels, Λ.sites = S :=
  let ⟨Λ, _, h⟩ := exists_levels (W := W) Set.countable_empty
  ⟨Λ.sites, Λ.sites_frame 1 ▸ (Λ.frame 1).ordinary.finite.countable, fun p 𝕜 => (h p 𝕜).imp fun _ => And.left⟩

def frames : 𝕜.ordinary.Levels := ((exists_frames W).choose_spec.2 p 𝕜).choose

theorem sites_frames (l) : (𝕜.frames.frame l).sites = (exists_frames W).choose :=
  (𝕜.frames.sites_frame l).trans ((exists_frames W).choose_spec.2 p 𝕜).choose_spec

def neutral : SitedFieldEmbedding (Const L) 𝕜.k := 𝕜.emb.comp (constants L).incl

def farModel (s : ℝ) : FarModel 𝕜.k n := fun w l => (𝕜.frames.frame (w * (s * density g))).model (l.2 / w) (vectors g l.1)
  (fun t => (res p α t).val) fun t => l.1 (address g t) / (w * density g)

theorem on_farModel (s w l) : On (exists_frames W).choose (𝕜.farModel g α s w l) :=
  𝕜.sites_frames _ ▸ Ordinary.Frame.on_model _ fun _ _ => .nat _

theorem farModel_mul (z : 0 < s) : 𝕜.farModel g α (s * p) = 𝕜.farModel g α s := by
  funext w l
  have pos := mul_pos w.2 (mul_pos z (density_pos g))
  rw [farModel, show w * (s * p * density g) = (p ^ 1 : ℕ) * (w * (s * density g)) by push_cast; ring]
  refine (𝕜.lucas (𝕜.frames.coarser pos (pow_pos p.2.pos 1)) (by rwa [𝕜.frames.scale_width pos]) fun t _ => ⟨𝕜.norm_natCast_le _, ?_⟩).symm
  simpa [Has, norm_sub_rev, -ZMod.natCast_val, ZMod.natCast_zmod_val] using 𝕜.has_int ((res p α t).val ^ (p : ℕ))

theorem farModel_act (k : GL (Fin n) 𝔸) (s) : (𝕜.farModel g α s).act k = 𝕜.farModel (k⁻¹ * g) α s := by
  funext w l
  have z := absDet_pos k
  rw [FarModel.act, farModel, farModel, show (Pos.det k * w).1 * (s * density g) = w * (s * density (k⁻¹ * g)) by simp [density_mul]; ring]
  congr 1
  · exact mul_div_mul_left _ _ z.ne'
  · ext; simp [address_mul]
  · ext; simp [address_mul, density_mul, mul_left_comm, mul_assoc]

structure Lifts [HasField n] (x : FarPoint n) : Prop where
  linear : x.IsLinear
  agree : Agree p g x.g
  has (i) : 𝕜.Has (x.α i) (α i)

end Residue

section
variable [HasField n]

@[simp] theorem Mirror.density_twist_mul (g) : density (twist n * g) = density g := by simp [density]

@[simps] def Crossing.twisted (c : Crossing n p) : Crossing n p := ⟨twist n * c.g, twist n * c.h, c.α, c.π, c.dot,
  map_mul finiteGL _ c.h ▸ mul_mem (twist_integral n) c.integral_h, by rw [c.g_eq, map_mul, dualGL_twist, mul_assoc]⟩

theorem Crossing.Apart.twisted {c : Crossing n p} {B} (a : c.Apart B) : c.twisted.Apart B :=
  ⟨a.le, fun z h => a.out z (by rwa [twisted_h, map_mul, dualGL_twist, address_mul, norm_real_twist] at h)⟩

end

variable (W n) in
structure Crossings where
  I : Type
  𝒰 : Ultrafilter I
  p : I → Nat.Primes
  𝕜 (i) : Residue W (p i)
  c (i) : Crossing n (p i)
  scale : I → ℝ
  scale_pos (i) : 0 < scale i
  apart (B) : ∀ᶠ i in 𝒰, (c i).Apart B ∧ (c i).swap.Apart B

namespace Crossings
variable (m : Crossings W n)

theorem farModel_twice (i) : (m.𝕜 i).farModel (m.c i).g (m.c i).α (m.scale i * density (m.c i).g * density (m.c i).h) =
    (m.𝕜 i).farModel (m.c i).g (m.c i).α (m.scale i) := by rw [mul_assoc, Crossing.density_mul, Residue.farModel_mul _ _ _ (m.scale_pos i)]

@[reducible] def swap : Crossings W n := ⟨m.I, m.𝒰, m.p, m.𝕜, fun i => (m.c i).swap, fun i => m.scale i * density (m.c i).g,
  fun i => mul_pos (m.scale_pos i) (density_pos _), fun B => (m.apart B).mono fun _ => And.symm⟩

abbrev field : Lin := FieldUltraproduct m.𝒰 fun i => (m.𝕜 i).k

abbrev const : SitedFieldEmbedding (Const L) m.field := .ulim m.𝒰 fun i => (m.𝕜 i).neutral

instance (g : m.I → GL (Fin n) 𝔸) (α : m.I → _) (s : m.I → ℝ) (w l) : HasLim fun i => (m.𝕜 i).farModel (g i) (α i) (s i) w l :=
  .of_on (Residue.exists_frames W).choose_spec.1 fun _ => Residue.on_farModel ..

def model : FarModel m.field n := fun w l => ulim m.𝒰 fun i => (m.𝕜 i).farModel (m.c i).g (m.c i).α (m.scale i) w l

theorem tendsto_p : Tendsto (fun i => (m.p i : ℝ)) m.𝒰 atTop := tendsto_atTop.2 fun B => (m.apart B).mono fun _ a => a.1.le

theorem tendsto_h : Tendsto (fun i => (m.c i).h) m.𝒰 (recedingFilter n) := fun _ s =>
  let ⟨B, h⟩ := (Crossing.eventually_recedingFilter s).exists; (m.apart B).mono fun _ a => h _ _ a.1

theorem tendsto_g : Tendsto (fun i => (m.c i).g) m.𝒰 (recedingFilter n) := m.swap.tendsto_h

theorem tendsto_cofinite : Tendsto m.p m.𝒰 cofinite :=
  le_cofinite_iff_eventually_ne.2 fun q => (m.tendsto_p.eventually_ne_atTop q).mono fun _ h e => h (congrArg (fun q : Nat.Primes => (q : ℝ)) e)

end Crossings

variable [HasField n]

variable (W n) in
structure Mirror extends Crossings W n where
  lifts (i) : (∃ x, (𝕜 i).Lifts (c i).g (c i).α x) ∧ ∃ y, (𝕜 i).Lifts (twist n * (c i).h) (c i).π y
  first (t : FarTest L n) : Tendsto (fun i => t.value (𝕜 i).neutral ((𝕜 i).farModel (c i).g (c i).α (scale i))) 𝒰 (𝓝 (genericCount W t))
  second (t : FarTest L n) :
    Tendsto (fun i => t.value (𝕜 i).neutral ((𝕜 i).farModel (twist n * (c i).h) (c i).π (scale i * density (c i).g))) 𝒰 (𝓝 (genericCount W t))

namespace Mirror
variable (m : Mirror W n)

instance : CoeOut (Mirror W n) (Crossings W n) := ⟨toCrossings⟩

theorem twist_cancel (g) : twist n * (twist n * g) = g := by rw [← mul_assoc, twist_mul_self, one_mul]

@[reducible] def symm : Mirror W n := ⟨⟨m.I, m.𝒰, m.p, m.𝕜, fun i => (m.c i).swap.twisted, fun i => m.scale i * density (m.c i).g,
    m.swap.scale_pos, fun B => (m.apart B).mono fun _ a => ⟨a.2.twisted, a.1.twisted⟩⟩,
  fun i => ⟨(m.lifts i).2, by rw [Crossing.twisted_h, twist_cancel]; exact (m.lifts i).1⟩, m.second,
  fun t => (m.first t).congr fun i => congrArg _ (by
    rw [Crossing.twisted_h, twist_cancel, Crossing.twisted_g, density_twist_mul]; exact (m.farModel_twice i).symm)⟩

theorem model_symm : m.symm.model = m.swap.model.act (twist n) := by
  funext w l
  exact congrArg (ulim m.𝒰) (funext fun i => (congr($(twist_inv n ▸ (m.𝕜 i).farModel_act (m.c i).h (m.c i).π (twist n) _) w l)).symm)

theorem model_swap : m.swap.model = m.symm.model.act (twist n) := by rw [model_symm, FarModel.act_act, twist_mul_self, FarModel.act_one]

theorem model_symm_symm : m.symm.symm.model = m.model := by
  funext w l
  simp only [Crossings.model, Crossing.twisted_g, Crossing.twisted_h, Crossing.swap_g, twist_cancel, density_twist_mul]
  exact congrArg (ulim m.𝒰) (funext fun i => congr($(m.farModel_twice i) w l))

theorem isGeneric : IsGeneric W m.const m.model := fun t => by
  have := tendsto_solutionCount_ulim m.𝒰 t.frame (fun i => (m.𝕜 i).neutral t.coeff)
    fun i s => (m.𝕜 i).farModel (m.c i).g (m.c i).α (m.scale i) (t.kind (t.frame s)) (t.label s)
  rw [RankTest.value, SitedFieldEmbedding.ultralimit_apply]
  exact tendsto_nhds_unique this (m.first t)

@[irreducible] def emb : SitedFieldEmbedding (Sht W n) (Sht W n) := @Classical.epsilon _ ⟨.id _⟩ fun σ =>
  ∀ {ι : Type} [Finite ι] (X : (Sht W n).Sub ι), m.isGeneric.emb (σ X) = m.symm.isGeneric.emb X

instance : CoeFun (Mirror W n) fun _ => ∀ {ι : Type} [Finite ι], (Sht W n).Sub ι → (Sht W n).Sub ι := ⟨fun m => @Lax.toFun _ _ m.emb.toLax⟩

end Mirror
end
end Grand
