import Gln.GaussianModel.Cohomology.Classes.Product.Defs
import Gln.GaussianModel.Cohomology.Classes.Product.Tensor
import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.ExternalProduct

noncomputable section
namespace GaussianCohomology
open RamanujanBound Variety Function TensorProduct CategoryTheory

variable {k K : Type} [Field k] [Field K] {X Y : Variety k} {W : Variety K} {R S N M : Type} [Ring R] [Algebra k R] [Ring S] [Algebra k S]
  [Ring N] [Algebra k N] [Ring M] [Algebra K M]

def _root_.RamanujanBound.Variety.Rep.component (E : X.Rep R) (g : X.G) : E →ₗ[R] E.Part g :=
  ⟨⟨fun m => ⟨E.proj g m, E.proj_mem ..⟩, fun _ _ => Rep.Part.ext (map_add ..)⟩, fun r m => Rep.Part.ext (Mod.proj_hom (E.op r) g m)⟩

@[simp] theorem _root_.RamanujanBound.Variety.Rep.val_component (E : X.Rep R) (g : X.G) (m : E) : (E.component g m).val = E.proj g m := rfl

namespace Pairing

structure Boxes (P : Pairing k R S N) (E : X.Rep R) (F : Y.Rep S) (G : (X.prod Y).Rep N) (b : E → F → G) : Prop where
  tensor : IsTensor (P.left : R →+* N) (P.right : S →+* N) b
  left (a : X.A) (m n) : b (a • m) n = (X.fst Y).ring a • b m n
  right (a : Y.A) (m n) : b m (a • n) = (X.snd Y).ring a • b m n
  mem {g h m n} : m ∈ E.deg g → n ∈ F.deg h → b m n ∈ G.deg (g, h)

variable {P : Pairing k R S N} {E : X.Rep R} {F : Y.Rep S} {G G' : (X.prod Y).Rep N} {b : E → F → G} {H : W.Rep M} {χ : N →+* M}

namespace Boxes
variable (h : P.Boxes E F G b)
include h

theorem proj (d : X.G) (e : Y.G) (m n) : G.proj (d, e) (b m n) = b (E.proj d m) (F.proj e n) := by
  refine E.induction (fun d' m hm => ?_) (by simp +contextual [h.tensor.add_left]) m
  refine F.induction (fun e' n hn => ?_) (by simp +contextual [h.tensor.add_right]) n
  rw [E.proj_eq_ite hm, F.proj_eq_ite hn]
  split_ifs with a c c
  · exact G.proj_of_mem (a ▸ c ▸ h.mem hm hn)
  · rw [h.tensor.zero_right]; exact G.proj_of_ne (h.mem hm hn) fun e => c congr(($e).2)
  all_goals rw [h.tensor.zero_left]; exact G.proj_of_ne (h.mem hm hn) fun e => a congr(($e).1)

theorem part (d : X.G) (e : Y.G) : IsTensor (P.left : R →+* N) (P.right : S →+* N)
    fun (m : E.Part d) (n : F.Part e) => (⟨b m.1 n.1, h.mem m.2 n.2⟩ : G.Part (d, e)) :=
  h.tensor.retract (E.component d) (F.component e) (G.component (d, e)) ⟨⟨Rep.Part.val, fun _ _ => rfl⟩, fun _ _ => rfl⟩
    (fun z => ⟨z.1, Rep.Part.ext (G.proj_of_mem z.2)⟩) (fun m n => Rep.Part.ext (h.proj d e m n))
    fun m n => ⟨m.1, n.1, Rep.Part.ext (E.proj_of_mem m.2), Rep.Part.ext (F.proj_of_mem n.2), rfl⟩

theorem map_smul (ρ : (X.prod Y).A →+* W.A) (g : G →ₛₗ[χ] H) (l : ∀ a m n, g (b (a • m) n) = ρ ((X.fst Y).ring a) • g (b m n))
    (r : ∀ a m n, g (b m (a • n)) = ρ ((X.snd Y).ring a) • g (b m n)) (a : (X.prod Y).A) (z : G) : g (a • z) = ρ a • g z := by
  have key (a : X.A) (c : Y.A) : (a ⊗ₜ c : X.A ⊗[k] Y.A) = (X.fst Y).ring a * (X.snd Y).ring c :=
    ((Algebra.TensorProduct.tmul_mul_tmul a 1 1 c).trans (by simp)).symm
  refine h.tensor.induction z (fun m n => ?_) (by simp +contextual) fun n z e => by rw [smul_comm, g.map_smulₛₗ, e, g.map_smulₛₗ, smul_comm]
  refine TensorProduct.inductionOn (motive := fun a : (X.prod Y).A => g (a • b m n) = ρ a • g (b m n)) a (fun a c => ?_) fun (a c : (X.prod Y).A) e e' => ?_
  · rw [key, mul_smul, ← h.right, ← h.left, l, r, map_mul, mul_smul]
  · exact (by rw [add_smul, map_add, e, e', map_add, add_smul] : g ((a + c) • b m n) = ρ (a + c) • g (b m n))

theorem map_mem (e : (X.prod Y).G → W.G) (g : G →ₛₗ[χ] H) (w : ∀ d d', ∀ m ∈ E.deg d, ∀ n ∈ F.deg d', g (b m n) ∈ H.deg (e (d, d')))
    {d} {z : G} (hz : z ∈ G.deg d) : g z ∈ H.deg (e d) :=
  (h.part d.1 d.2).induction (p := fun z => g z.1 ∈ H.deg (e d)) ⟨z, hz⟩ (fun m n => w _ _ _ m.2 _ n.2)
    (fun _ _ a c => by rw [Rep.Part.val_add, map_add]; exact add_mem a c) fun n z a => (g.map_smulₛₗ n z.1).symm.subst (motive := (· ∈ H.deg (e d))) (H.act_mem _ a)

theorem exists_over (f : Map W (X.prod Y)) (χ : N →+* M) (c : E → F → H) (hc : Bilinear (χ.comp (P.left : R →+* N)) (χ.comp (P.right : S →+* N)) c)
    (l : ∀ a m n, c (a • m) n = ((X.fst Y).comp f).ring a • c m n) (r : ∀ a m n, c m (a • n) = ((X.snd Y).comp f).ring a • c m n)
    (w : ∀ {d e m n}, m ∈ E.deg d → n ∈ F.deg e → c m n ∈ H.deg (f.deg (d, e))) :
    ∃ g : G →ₛₗ[χ] H, (∀ m n, g (b m n) = c m n) ∧ (∀ a z, g (a • z) = f.ring a • g z) ∧ ∀ d, ∀ z ∈ G.deg d, g z ∈ H.deg (f.deg d) := by
  obtain ⟨g, e⟩ := h.tensor.exists_semilinear (χ := χ) hc (fun _ => rfl) fun _ => rfl
  exact ⟨g, e, h.map_smul _ g (by simp only [e]; exact l) (by simp only [e]; exact r), fun _ _ => h.map_mem f.deg g fun _ _ m a n c => e m n ▸ w a c⟩

theorem exists_hom {E' : X.Rep R} {F' : Y.Rep S} {b'} (h' : P.Boxes E' F' G' b') (u : E ⟶ E') (v : F ⟶ F') :
    ∃ w : G ⟶ G', ∀ m n, w (b m n) = b' (u m) (v n) := by
  obtain ⟨g, e, s, m⟩ := h.exists_over (H := G') (.id _) (.id N) (fun m n => b' (u m) (v n))
    ⟨by simp [h'.tensor.add_left], by simp [h'.tensor.add_right], fun x m n => (congrArg (b' · _) (u.comm x m)).trans (h'.tensor.smul_left x ..),
      fun x m n => (congrArg (b' _) (v.comm x n)).trans (h'.tensor.smul_right x ..)⟩
    (fun _ _ _ => by rw [LinearMap.map_smul]; exact h'.left ..) (fun _ _ _ => by rw [LinearMap.map_smul]; exact h'.right ..)
    fun a c => h'.mem (u.mod.map_mem a) (v.mod.map_mem c)
  exact ⟨⟨⟨⟨g.toAddHom, s⟩, m _ _⟩, g.map_smul⟩, e⟩

theorem like {b'} (h' : P.Boxes E F G' b') : G.Like G' :=
  let ⟨w, e⟩ := h.exists_hom h' (𝟙 E) (𝟙 F); Rep.like_of_bijective w (h.tensor.bijective h'.tensor w.lin e)

theorem twist (d : X.G) (e : Y.G) : P.Boxes (E.twist d) (F.twist e) (G.twist (d, e)) b := ⟨h.tensor, h.left, h.right, h.mem⟩

theorem map {M : Type} [Ring M] [Algebra k M] {Q : Pairing k R S M} {φ : N →ₐ[k] M} {H : (X.prod Y).Rep M} {u} (i : Rep.IsMap φ G H u)
    (l : ∀ x, φ (P.left x) = Q.left x) (r : ∀ x, φ (P.right x) = Q.right x) : Q.Boxes E F H fun m n => u (b m n) :=
  ⟨h.tensor.induced i.induces.induced l r, fun _ _ _ => by rw [h.left, LinearMap.map_smul], fun _ _ _ => by rw [h.right, LinearMap.map_smul],
    fun a c => u.map_mem (h.mem a c)⟩

theorem comap {R' S' : Type} [Ring R'] [Algebra k R'] [Ring S'] [Algebra k S'] {φ : R' →ₐ[k] R} {ψ : S' →ₐ[k] S} {E' F' u v}
    (i : Rep.IsMap φ E' E u) (j : Rep.IsMap ψ F' F v) : (P.comap φ ψ).Boxes E' F' G fun m n => b (u m) (v n) :=
  ⟨h.tensor.comap i.induces.induced j.induces.induced P.commute, fun _ _ _ => by rw [LinearMap.map_smul, h.left],
    fun _ _ _ => by rw [LinearMap.map_smul, h.right], fun a c => h.mem (u.map_mem a) (v.map_mem c)⟩

end Boxes

variable (k R S) in
@[simps] def free : Pairing k R S (R ⊗[k] S) :=
  ⟨Algebra.TensorProduct.includeLeft, Algebra.TensorProduct.includeRight, fun _ _ => by simp [Commute, SemiconjBy]⟩

theorem boxes_free {G : (X.prod Y).Rep (R ⊗[k] S)} (μ : IsBox E.toMod F.toMod G.toMod)
    (act : ∀ r s m n, μ.equiv (E.act r m ⊗ₜ F.act s n) = G.act (r ⊗ₜ s) (μ.equiv (m ⊗ₜ n))) : (free k R S).Boxes E F G fun m n => μ.equiv (m ⊗ₜ n) := by
  simp only [← Rep.smul_def] at act
  refine ⟨⟨⟨by simp [add_tmul], by simp [tmul_add], fun x => by simpa using act x 1, fun x => by simpa using act 1 x⟩, fun T _ _ f h => ?_,
    fun A e => μ.equiv.surjective.forall.2 fun z => z.inductionOn e (by simp +contextual [add_mem])⟩, μ.smul_left, μ.smul_right, μ.mem⟩
  obtain ⟨g, e⟩ : ∃ g : G →+ T, ∀ m n, g (μ.equiv (m ⊗ₜ n)) = f m n :=
    ⟨(liftAddHom (R := k) (.mk' (fun m => .mk' (f m) (h.2 m)) fun _ _ => AddMonoidHom.ext (h.1 _ _)) fun c m n => show f (c • m) n = f m (c • n) by
      rw [← algebraMap_smul R, ← algebraMap_smul S c n, h.3, h.4]; simp only [RingHom.coe_coe, AlgHom.commutes]).comp μ.equiv.symm.toAddMonoidHom, fun _ _ => by simp; rfl⟩
  refine ⟨⟨g.toAddHom, fun x => μ.equiv.surjective.forall.2 fun z => show g (x • _) = x • g _ from ?_⟩, e⟩
  refine x.inductionOn (fun r s => ?_) (by simp +contextual [add_smul])
  refine z.inductionOn (fun m n => ?_) (by simp +contextual)
  rw [← act, e, e, h.3, h.4]; simp [smul_smul]

variable (E F)

theorem exists_boxes_outer : ∃ b, (free k R S).Boxes E F ((E.pull (X.fst Y)).outer (F.pull (X.snd Y))) b :=
  ⟨_, boxes_free (G := (E.pull (X.fst Y)).outer (F.pull (X.snd Y))) (E.isBox F.toMod) fun _ _ _ _ => rfl⟩

variable (P) in
theorem exists_boxes : ∃ b, P.Boxes E F (P.box E F) b :=
  let ⟨_, h⟩ := exists_boxes_outer E F; ⟨_, h.map (Rep.isMap _ P.both) (by simp) (by simp)⟩

variable {E F} in
theorem Boxes.like_box (h : P.Boxes E F G b) : (P.box E F).Like G := let ⟨_, h'⟩ := P.exists_boxes E F; h'.like h

end Pairing
end GaussianCohomology
