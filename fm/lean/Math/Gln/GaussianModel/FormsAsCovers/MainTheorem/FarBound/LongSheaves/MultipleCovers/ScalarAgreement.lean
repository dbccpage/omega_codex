import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.Cone.SubspaceFiltration
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.Cone.ApproximatelyExactProduct
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.SecondQuotient.AmbientModule
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.Kernels.KernelFlow

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Far.Double

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Limit Filter Topology Set Diagonal Diagonal.Seeds
open Grand.Variety hiding Term
open FormsAsCovers.Cover.Model (Special)
open MulOpposite (op)
open Wide (acting)

variable {P : Type} [Limit.Divisors P] {d : ℕ} {X : Summit.Model P d} {a : X.F}

theorem fixed_map {K F : Type} [OpField K] [OpField F] (φ : K →ₒ F) {a : K} (fix : ∀ g : 𝔖, g • a = a) (g : 𝔖) : g • φ a = φ a := by rw [← map_smul, fix]

theorem ev_fixed {K : Type} [OpField K] {a : K} (fix : ∀ g : 𝔖, g • a = a) : ev a = a := fix _

theorem x_smul {B : Fibration X} (Z : B.Seed) (S : B.Square) (fix : ∀ g : 𝔖, g • a = a) (m : a ∈ range (emb B.L X.F)) (u : (Z.pairing S).U) :
    (Z.pairing S).x (X.self.embed a) • u = op ((Z.pairing S).ι (X.self.embed a)) • u := by
  obtain ⟨z, rfl⟩ := S.vec_surjective u
  have same : S.x a = S.y a := m.elim fun b e => e ▸ S.agree b
  have still := fixed_map S.y fix
  rw [show (Z.pairing S).x (X.self.embed a) = _ from twice_mk S.x fun _ => a, show (Z.pairing S).ι (X.self.embed a) = _ from raise_mk fun _ => a]
  refine (Z.smul_vec S _ z).trans (.trans (congrArg (Z.vec S) (funext fun q => ?_)) (S.op_vec _ z).symm)
  rw [same, ev_fixed still, ev_fixed still]
  obtain ⟨T, -, lies⟩ := exists_lies (z q)
  exact (commute_of_lies lies (.of_fixed still)).eq.symm

def agreeing {B : Diagonal.Base X} {c} {S : Pairing X} (𝓢 : S.Scene (B := B) c) {K : Type} [Ring K] (σ : K →+* Module.End 𝓢.R 𝓢.N) (τ : K →+* Module.End 𝓢.R 𝓢.T.A) :
    Subring K where
  carrier := {s | Wide.Over 𝓢 (σ s) (τ s)}
  zero_mem' := ⟨by simp, by simp⟩
  one_mem' := ⟨by simp, by simp⟩
  add_mem' a b := ⟨by simp [a.comm, b.comm], by simp [a.mul, b.mul]⟩
  mul_mem' a b := ⟨by simp [a.comm, b.comm], by simp [a.mul, b.mul]⟩
  neg_mem' a := ⟨by simp [a.comm], by simp [a.mul]⟩

def smallRing (B : Fibration X) : Subring X.self.Ring := .closure (Transport.fixed X.self '' {a | (∀ g : 𝔖, g • a = a) ∧ a ∈ range (emb B.Ω X.F)})

theorem fixed_small {B : Fibration X} {s} (m : s ∈ smallRing B) (g : 𝔖) : g • X.self.fn s = X.self.fn s :=
  RingHom.eqOn_set_closure (f := (MulSemiringAction.toRingHom 𝔖 _ g).comp X.self.fn) (g := X.self.fn) (forall_mem_image.2 fun _ k => fixed_map X.self.embed k.1 g) m

variable [NeZero d]

omit [NeZero d] in
theorem over_ambient {B wide β F₀ t} {κ : Diagonal.Kernel (X := X) B wide β F₀} (f : Subquotient₃.ScaledKernel κ t) (A : MatrixSequenceModule X) {s : X.self.Fn} (fix : ∀ g : 𝔖, g • s = s)
    (same : ∀ u : κ.S.U, κ.S.x (f.φ s) • u = op (κ.S.ι (f.φ s)) • u) : Wide.Over (f.scene A) (A.y (raise s)) ((Second.native f A).y s) := by
  refine ⟨fun φ v => ?_, fun u v => ?_⟩
  · obtain ⟨T, -, lies⟩ := exists_lies (f.ψ φ)
    exact LinearMap.congr_fun ((commute_of_lies lies (.of_fixed (fixed_map raise fix))).map A.y).eq.symm v
  refine ((f.scene A).T.smul_mul (κ.S.x (ev (f.φ s))) u v).symm.trans ?_
  rw [ev_fixed (fixed_map f.φ fix), same, Pairing.Product.mul_smul, ← f.flows.back]; rfl

variable {L : Lin} [World L] [Arith L] {n d₀ o : ℕ} [HasField n] [NeZero n] {P₀ α ι : Type} [Limit.Divisors P₀] [Fintype α] [Fintype ι] {𝓖 : Grand.Setting L n}
  {X₀ : Summit.Model P₀ d₀} {t : ℚ} {turn : (α → Special n) → P → P} {c : P → Grand.Chain (Graph.base n)} {R : Seeded o ι 𝓖 X X₀ turn c} {U : Set (GL (Fin n) 𝔸)}

theorem over_any (T : R.Thin U) (p : 0 < t) (A : MatrixSequenceModule X) {s} (m : s ∈ smallRing R.ready.B.toFibration) :
    Wide.Over ((T.flowed p).scene A) (A.y (raise (X.self.fn s))) (acting (Second.native (T.flowed p) A) s) := by
  refine (Subring.closure_le (t := agreeing ((T.flowed p).scene A) (A.y.comp ((raise (F := X.F)).toRingHom.comp X.self.fn)) (acting (Second.native (T.flowed p) A)))).2 ?_ m
  rintro _ ⟨_, ⟨fix, b, rfl⟩, rfl⟩
  refine over_ambient (T.flowed p) A (s := X.self.embed (emb R.ready.B.Ω X.F b)) (fixed_map X.self.embed fix) ?_
  rw [show (T.flowed p).φ (X.self.embed (emb R.ready.B.Ω X.F b)) = X.self.embed (R.ready.Φ.hom t (emb R.ready.B.Ω X.F b)) from twice_mk _ fun _ => _]
  exact x_smul R.seed _ (fixed_map _ fix) (R.ready.B.le ⟨_, R.ready.Φ.emb_onSmall p b⟩)

theorem over_limit (T : R.Thin U) (p : 0 < t) {A : Native X} (L : A.Limit) {s} (m : s ∈ smallRing R.ready.B.toFibration) :
    Wide.Over ((T.flowed p).scene L.host) (L.w (termwise X (X.self.fn s))) (acting (Second.native (T.flowed p) L.host) s) := L.y_raise _ ▸ over_any T p L.host m

theorem over_small (T : R.Thin U) (p : 0 < t) {A : Native X} (L : A.Limit) {s} (m : s ∈ smallRing R.ready.B.toFibration) :
    Wide.Over ((T.flowed p).scene L.host.even) (L.w (termwise X (X.self.fn s))) (acting (Second.native (T.flowed p) L.host.even) s) :=
  Eq.subst (motive := fun σ => Wide.Over ((T.flowed p).scene L.host.even) σ _) ((congrArg L.host.y (ev_fixed (fixed_map raise (fixed_small m)))).trans (L.y_raise _))
    (over_any T p L.host.even m)

end FormsAsCovers.Summit.Far.Double
