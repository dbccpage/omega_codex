import Gln.GaussianModel.ArthurParameters.Tower.SheafBundleProduct
import Gln.GaussianModel.ArthurParameters.Tower.SaturatedDescent
import Gln.GaussianModel.ArthurParameters.Tower.Defs

namespace ArthurParameters.Tower

open CategoryTheory RamanujanBound Variety Spectator Function Filter

noncomputable section

variable {k : Type} [Field k] {q : ℕ} {X : Variety k} {𝔏 𝔅 : (base k q).Alg} {𝒜 : X.Alg} (F : Spectator.Sheaf 𝔏 ⥤ X.Mod) (g₀ : X.G) {σ : X.Form}
  {N : Spectator.Sheaf 𝔏} {M : (X.prod (base k q)).Mod}

abbrev bounded : Spectator.Sheaf 𝔏 ⥤ X.Mod where
  obj N := (F.obj N).sub ((F.obj N).spanDeg {g₀})
  map {_ N} f := ⟨(F.map f).hom.restrict (Mod.spanDeg_le (S := ((F.obj N).spanDeg {g₀}).comap (F.map f).hom) |>.2
    fun _ b _ m => Mod.mem_spanDeg ((F.map f).map_mem m) b), (F.map f).map_mem⟩
  map_id N := Mod.hom_ext fun m => Subtype.ext congr(($(F.map_id N)).hom m.1)
  map_comp f g := Mod.hom_ext fun m => Subtype.ext congr(($(F.map_comp f g)).hom m.1)

variable {F}

theorem Splits.bounded (h : Splits F σ) (τ : X.Form) (poles : ∀ N, ∀ x ∈ (F.obj N).deg (g₀ + σ.deg), τ.val • x ∈ (F.obj N).spanDeg {g₀}) :
    Splits (bounded F g₀) (σ * τ) := by
  have := h.additive
  have key {M N r} (m : r ∈ (F.obj M).homDeg (F.obj N) σ.deg) :
      ∃ t ∈ ((Tower.bounded F g₀).obj M).homDeg ((Tower.bounded F g₀).obj N) (σ * τ).deg, ∀ x, (t x).1 = τ.val • r x.1 :=
    ⟨(τ.val • r).restrict (Mod.spanDeg_le (S := ((F.obj N).spanDeg {g₀}).comap (τ.val • r)) |>.2 (by rintro _ rfl x d; exact poles N _ (m _ _ d))),
      fun _ _ d => (F.obj N).smul_mem' τ.mem (m _ _ d) (by rw [Form.deg_mul]; abel), fun _ => rfl⟩
  refine ⟨⟨fun {_ _ f g} => Mod.hom_ext fun m => Subtype.ext congr(($(F.map_add (f := f) (g := g))).hom m.1)⟩, fun {_ _ _ u v} s => ?_⟩
  obtain ⟨i, r, hr, t, ht, a, b⟩ := h.out s
  obtain ⟨⟨r', hr, e⟩, t', ht, e'⟩ := And.intro (key hr) (key ht)
  refine ⟨fun _ _ e => Subtype.ext (i (congrArg Subtype.val e)), r', hr, t', ht, fun m => Subtype.ext ?_, fun m => Subtype.ext ?_⟩
  · refine congr((F.map u).hom $(e m) + $(e' _)).trans (?_ : _ + τ.val • t (F.map v m.1) = (σ.val * τ.val) • m.1)
    rw [map_smul, ← smul_add, a, mul_comm, mul_smul]
  · refine congr((F.map v).hom $(e' m)).trans (?_ : _ = (σ.val * τ.val) • m.1)
    rw [map_smul, b, mul_comm, mul_smul]

theorem Slices.mem_span (S : Slices F N M) (j x) (h : x ∈ (F.obj (N.twist j)).spanDeg {g₀}) : S.of j x ∈ M.spanDeg (.range fun j : ℕ => (g₀, (j : ℤ))) :=
  (Mod.spanDeg_le (S := (M.spanDeg _).comap (S.of j))).2 (by rintro _ rfl x d; exact Mod.mem_spanDeg ((S.bij j _).1 d) ⟨j, rfl⟩) h

def Slices.bounded (S : Slices F N M) : Slices (bounded F g₀) N (M.sub (M.spanDeg (.range fun j : ℕ => (g₀, (j : ℤ))))) where
  of j := (S.of j).restrict (S.mem_span g₀ j)
  mul a b _ h x := Subtype.ext (S.mul a b h x.1)
  bij j g := ⟨fun _ => ((S.bij j g).1 ·), fun _ a _ b e => Subtype.ext ((S.bij j g).injOn a b (congrArg Subtype.val e)), fun m d => by
    suffices ∀ a : (X.prod (base k q)).A, M.proj (g, (j : ℤ)) (a • m.1) ∈ ((F.obj (N.twist j)).spanDeg {g₀}).toAddSubgroup.map (S.of j).toAddMonoidHom by
      obtain ⟨x, hx, e⟩ := this 1
      refine ⟨⟨_, (F.obj _).proj_mem_of_mem hx g⟩, Mod.proj_mem .., Subtype.ext ?_⟩
      rw [one_smul, M.proj_of_mem (m := m.1) d] at e
      exact ((F.obj _).proj_comm M (S.of j) (e := fun g => (g, (j : ℤ))) (fun _ _ => congrArg Prod.fst) (fun g => (S.bij j g).1) g x).symm.trans
        ((congrArg _ e).trans (M.proj_of_mem d))
    refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ u v a => by rw [smul_add, map_add]; exact add_mem (u a) (v a))
      (fun _ _ _ u a => by rw [smul_smul]; exact u _) m.2
    rintro _ ⟨_, ⟨i, rfl⟩, h⟩ a
    obtain ⟨x, hx, rfl⟩ := (S.bij i g₀).surjOn h
    induction a using (X.prod (base k q)).O.induction with
    | add _ _ u v => rw [add_smul, map_add]; exact add_mem u v
    | mem l a ha =>
    rw [M.proj_eq_ite (M.smul_mem ha h)]
    split_ifs with e; swap; · exact zero_mem _
    refine prod_induction (C := fun a : (X.prod (base k q)).A => a • S.of i x ∈ _) ha (fun u _ v hv => ?_) fun a b u v =>
      Set.mem_of_eq_of_mem (add_smul (R := (X.prod (base k q)).A) a b _) (add_mem u v)
    replace hv : v ∈ (base k q).deg (j - i : ℤ) := eq_sub_of_add_eq (G := ℤ) (congrArg Prod.snd e) ▸ hv
    refine ⟨u • F.map (N.self.hom i j hv) x, Submodule.smul_mem _ _ (Mod.mem_spanDeg ((F.map _).map_mem hx) rfl), ((S.of j).map_smulₛₗ ..).trans ?_⟩
    rw [S.mul, smul_smul]
    exact congrArg (fun a : (X.prod (base k q)).A => a • S.of i x) ((Algebra.TensorProduct.tmul_mul_tmul u 1 1 v).trans (congrArg₂ _ (mul_one u) (one_mul v)))⟩

variable (𝔏 𝔅 𝒜) in
theorem eventually_hasPoles (c : Segre q X) (s : X.Form) {m n : ℕ} (pos : 0 < m) (hs : s.deg = m • c.S.deg) (hσ : σ.deg = n • s.deg) {ε : ℝ} (hε : 0 ≤ ε) (D C : ℕ) :
    ∀ᶠ d : ℕ in atTop, ∀ j b : ℕ, ε * b + d ≤ j * m → ∃ a a' : ℕ, (s ^ a * σ ^ a').deg = ((d + j) * m) • c.S.deg ∧
    ∀ {E : Type} [SmallCategory E] [Preadditive E] {R : Type} [Ring R] (V : Values 𝔏 𝒜 E) (U : E ⥤ ModuleCat.{0} R) [U.Additive], Splits (V.el U) σ →
      (∀ N, ((V.el U).obj N).SmallPoles c.S.deg s.val m ε D C) → ∀ {N : Spectator.Sheaf 𝔏} (α : N.Second 𝔅) (t : (X.prod (base k q)).A),
      HasPoles (plain (V.total α)) U c.r c.coords.S.deg (t * (X.fst _).ring (s ^ a * σ ^ a').val) b := by
  have big (x : ℝ) : ∃ l : ℕ, x ≤ l * m := (exists_nat_ge x).imp fun l h => h.trans (le_mul_of_one_le_right l.cast_nonneg (mod_cast pos))
  obtain ⟨l, hl⟩ := big (ε * (D + n * m : ℕ) + C)
  choose e leray using exists_leray 𝔏 (σ * s ^ l)
  obtain ⟨E, hE⟩ : ∃ E, ∀ i < c.r, e (i + 1) ≤ E := ⟨_, fun i h => Finset.le_sup (f := fun i => e (i + 1)) (Finset.mem_range.2 h)⟩
  filter_upwards [eventually_ge_atTop (C + E * (n + l) + 1)] with d le j b hb
  obtain ⟨p, hp⟩ := Nat.exists_eq_add_of_le le
  refine ⟨p + 1 + C + E * l + j, E, by simp only [Form.deg_mul, Form.deg_pow, hσ, hs, hp]; module, fun V U _ split poles N α t => ?_⟩
  obtain ⟨S⟩ := V.nonempty_slices α U
  have clear (b j : ℕ) (le : ε * b + C ≤ j * m) x (h : x ∈ ((plain (V.total α)).mod U).deg (b • c.coords.S.deg)) :
      (X.fst (base k q)).ring (s.val ^ j) • x ∈ Mod.spanDeg _ (.range fun j : ℕ => (D • c.S.deg, (j : ℤ))) := by
    obtain ⟨x, d, rfl⟩ := (S.bij b _).surjOn (c.nsmul_deg b ▸ h)
    exact (S.of b).map_smulₛₗ .. ▸ S.mem_span _ _ _ ((poles _).poles b j le x d)
  refine ⟨Mod.spanDeg _ (.range fun j : ℕ => (D • c.S.deg, (j : ℤ))), inferInstance, (X.fst _).form (s ^ j),
    t * (X.fst _).ring (s.val ^ (p + 1)) * (X.fst _).ring (s.val ^ C * (σ * s ^ l).val ^ E), ?_, fun r x h => ?_, fun a x h => ⟨fun le => ?_, ?_⟩, fun i lt a x h => ?_⟩
  · simp only [Map.form, Form.val_mul, Form.val_pow, map_mul, map_pow]; ring
  · exact (Mod.spanDeg_le (S := .comap ((plain (V.total α)).op U r).hom (Mod.spanDeg _ (.range fun j : ℕ => (D • c.S.deg, (j : ℤ)))))).2
      (fun _ b _ e => Mod.mem_spanDeg (((plain (V.total α)).op U r).map_mem e) b) h
  · exact clear a j (le_trans (by gcongr; omega) hb) x h
  · obtain ⟨u, le⟩ := big (ε * a + C)
    refine ⟨u, ?_⟩
    convert Submodule.smul_mem _ ((t * (X.fst _).ring (s.val ^ (p + C + E * l + j) * σ.val ^ E)) ^ u) (clear a u le x h) using 1
    rw [smul_smul]; congr 1
    simp only [Form.val_mul, Form.val_pow, map_mul, map_pow]; ring
  obtain ⟨y, hy, w⟩ := (leray (i + 1) (split.bounded (D • c.S.deg) (s ^ l) fun N x h => (poles N).poles _ l hl x (Mod.mem_of_eq _ h (by rw [hσ, hs]; module)))
    (S.bounded _) a).2 (a • c.S.deg + j • s.deg) x (by rw [c.nsmul_deg] at h; exact h)
  have := congrArg ((X.fst _).mapH _ ((S.bounded _).of a)) ((poles _).higher i ((e (i + 1) * (n + l) + j) * m + a) y
    (Mod.mem_of_eq _ hy (by simp only [Form.deg_mul, Form.deg_pow, hσ, hs]; module)))
  rw [LinearMap.map_smulₛₗ, w, map_zero, smul_smul, ← map_mul] at this
  rw [← pow_sub_mul_pow _ (hE i lt), mul_left_comm (s.val ^ C), map_mul _ (_ ^ (E - _)), mul_smul, mul_smul _ ((X.fst _).ring (_ * _)), this, smul_zero, smul_zero]

theorem Glues.bijOn {K : Type} [Field K] {D : LenCat K} [X.Projective] {N : GrMod 𝔅.deg (GrMod 𝒜.deg D)} (h : Glues N) (e : Enlargement D)
    (sat : ∀ j, X.SaturatedOn .univ ((plain (N.obj j)).mod e.F)) (g : X.G) (j : ℕ) :
    letI M := (plain (Balanced.nest h.scalar)).mod e.F; Set.BijOn ((X.prod (base k q)).toH M) (M.deg (g, (j : ℤ))) ((M.H 0).deg (g, (j : ℤ))) := by
  have b : Balanced N := h.scalar
  let M := (plain b.nest).mod e.F
  have bij (j : ℤ) : Bijective (X.toH (slice M j)) := by
    obtain ⟨f, bij, -⟩ := b.exists_of e.F j
    have i : _ ≅ slice M j := (X.fst _).isoPushOf (M.twist (0, j)) _ f fun g => by convert bij g using 2; exact congrArg M.deg (Prod.fst_add_snd ((g, j) : X.G × ℤ))
    exact (Bijective.of_comp_iff _ (Mod.equiv i).bijective).1 ((X.congrH 0 (Mod.equiv i)).bijective.comp (sat j).bijective_toH_of_saturatedOn)
  let of (j : ℤ) : e.F.obj ((N.obj j).obj g) →+ M := (plain b.nest).of e.F (g, j)
  have smul (j : ℤ) (n : ℕ) l x : elementT X l ^ n • of j x = of (j + n) (e.F.map ((N.act j (j + n : ℤ) (coord 𝔅 l ^ n)).app g) x) :=
    ((plain b.nest).smul_of e.F (a := (g, j)) (b := (g, (j + n : ℤ))) (baseCoordinate_pow_mem_deg l n) (Prod.ext (zero_add g) (add_comm (n : ℤ) j)) x).trans
      (congrArg (fun u => of (j + n) (e.F.map u x)) (.trans (congrArg (b.act (g, j) (g, (j + n : ℤ)))
        (show algebraMap _ _ (elementT X l ^ n) = _ by rw [map_pow, map_pow, elementT, algebraMap_snd]; rfl)) (b.act_inr ..)))
  have inj (j : ℕ) x (z : (X.prod (base k q)).toH M (of j x) = 0) : x = 0 := by
    obtain ⟨y, d, w⟩ := (inc_bijOn M j g).surjOn (show of j x ∈ _ from GrMod.of_mem ..)
    obtain ⟨n, z⟩ := (eventually_all.2 fun l => (edge_local M l j 0 g).1 _ ((slice M j).toH.map_mem d) ((Map.mapH_toH ..).trans (w ▸ z))).exists
    refine (h.out e j n g).injOn trivial trivial (funext fun l => .trans (((plain b.nest).of_eq_zero e.F (a := (g, (j + n : ℤ)))).1 ((smul j n l x).symm.trans ?_)) (map_zero _).symm)
    rw [← w, ← inc_mul M l n rfl, (map_eq_zero_iff _ (bij _).1).1 ((mapH_toH ..).symm.trans (z l)), map_zero]
  have inj' (j : ℕ) : Injective fun x => (X.prod (base k q)).toH M (of j x) := (injective_iff_map_eq_zero (((X.prod (base k q)).toH M).toAddMonoidHom.comp (of j))).2 (inj j)
  refine ⟨fun _ => M.toH.map_mem, fun _ a _ a' w => ?_, fun c d => ?_⟩
  · obtain ⟨⟨x, rfl⟩, y, rfl⟩ := And.intro ((GrMod.mem_deg ..).1 a) ((GrMod.mem_deg ..).1 a')
    exact congrArg _ (inj' j w)
  obtain ⟨n, z⟩ := (eventually_all.2 fun l => (edge_local M l j 0 g).2 c d).exists
  have ex (l : Fin (q + 1)) : ∃ y, (X.prod (base k q)).toH M (of (j + n) y) = elementT X l ^ n • c := by
    obtain ⟨y, w⟩ := (bij _).2.exists.1 (z l)
    obtain ⟨m, a, w⟩ := Mod.exists_preimage M.toH (g := (g, (j + n : ℤ))) ((M.H 0).smul_mem' (baseCoordinate_pow_mem_deg l n) d (Prod.ext (zero_add g) (add_comm (n : ℤ) j)))
      ⟨_, (Map.mapH_toH ..).symm.trans w⟩
    obtain ⟨y, rfl⟩ := (GrMod.mem_deg ..).1 a
    exact ⟨y, w⟩
  choose y hy using ex
  obtain ⟨x, -, rfl⟩ := (h.out e j n g).surjOn (a := y) fun l l' => inj' (j + n + n) (by
    refine (congrArg ((X.prod (base k q)).toH M) (smul (j + n) n l (y l'))).symm.trans (.trans ?_ (congrArg ((X.prod (base k q)).toH M) (smul (j + n) n l' (y l))))
    rw [map_smul, map_smul, hy, hy, smul_comm])
  exact ⟨of j x, GrMod.of_mem .., sub_eq_zero.1 ((exists_boundary M n).1 _ fun l => by rw [smul_sub, ← map_smul, smul, hy, sub_self])⟩

end

end ArthurParameters.Tower
