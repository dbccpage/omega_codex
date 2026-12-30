import Gln.GaussianModel.Cohomology.Spreading.FibredSubschemes
import Gln.GaussianModel.Ramanujan.Variety.Smooth.RegularAlong
import Gln.GaussianModel.Cohomology.Classes.CartesianSquares.Tor

noncomputable section

namespace GaussianCohomology.Spread.Fibred

open Finset RamanujanBound Variety Function CategoryTheory Filter

variable {k : Type} [Field k] {P W : Variety k} {σ : Type} [Fintype σ] [LinearOrder σ] {p : Map P W} (F : Fibred p σ) [p.Linear] [W.Projective] [P.Projective]
  {R : Type} [Ring R] [Algebra k R] [Norm R] [Neumann R] {L L' Z : P.Rep R} {T : W.Rep R} {j J : ℤ} {m : W.Form} {D : Finset σ}

variable (W R) in
theorem exists_flat [W.IsSmooth] : ∃ d, ∀ T : W.Rep R, T.Syzygy d → W.FlatOn .univ T := by
  have like {E F : W.Rep R} (e : E.Like F) (n) := e.congr (fun E => W.ProjDimLE .univ E n) fun _ _ _ i => propext i.projDimLE_iff
  suffices ∀ a n, a + n = W.dim → ∀ T : W.Rep R, T.Syzygy a → W.ProjDimLE .univ T n from
    ⟨W.dim, fun T s x hx => have := Bundles.projDimLE_zero_iff₂.1 (this _ 0 rfl T s x hx); inferInstance⟩
  intro a
  induction a with
  | zero => exact fun n e T _ => ((IsSmooth.out (X := W)).regular.projDimLE T.toMod).mono (by simp [Set.subset_def]) (by omega)
  | succ a ih =>
    rintro n e T ⟨L, Q, ⟨_, _, _, u, v, s, l₁, l₂, l₃⟩, ⟨V, _, _, _, _, -, -, g, free⟩, h⟩
    exact (like l₁ n).mpr (.kernel (.of_injective s.inj) (.of_exact s.exact) (.of_surjective s.surj)
      ((like (free.symm.trans l₂) n).mp (projDimLE_of_projective (M := TensorProduct k W.A V))) ((like l₃ _).mp (ih _ (by omega) Q h)))

omit [Norm R] [Neumann R] [P.Projective] in
theorem exists_twist_H (E : P.Rep R) (g : P.G) : ∃ e : (E.twist g).H 0 ⟶ (E.H 0).twist g, Bijective e.hom :=
  ⟨⟨⟨LinearMap.id (M := P.H 0 E), fun {d} _ h => (E.cohomologyDegreePart_twist g 0 d).le h⟩, fun r x =>
    (LinearMap.congr_fun ((E.twist g).act_H 0 r) x).trans (LinearMap.congr_fun (E.act_H 0 r) x).symm⟩, bijective_id⟩

theorem exists_cover (s : T.IsSheaf) : ∃ (L : W.Rep R) (u : L ⟶ T), L.IsFree ∧ ∀ a ∈ W.irr, ∀ y, y ∈ sat a u.hom.range := by
  obtain ⟨h, g, hh, r⟩ := id s
  obtain ⟨d, _, -, H⟩ := Rep.exists_resolution hh g
  obtain ⟨K, rfl, H⟩ := H R T r
  have free : (W.freeOn R (((K 0).H 0).Part (d 0)) (-d 0)).IsFree := ⟨_, _, _, _, _, s.finite .., s.projective .., _, .refl _⟩
  obtain ⟨_, v, e⟩ := (H 0).1.exists_shortExact
  replace e := e.surj
  generalize W.freeOn R (((K 0).H 0).Part (d 0)) (-d 0) = L at *
  let w := Rep.copair v (-(K 0).toH)
  have mem (x y) : (x, y) ∈ w.hom.ker ↔ v x = W.toH (K 0) y := by simp [w, add_neg_eq_zero, Variety.Rep.Hom.hom]
  refine ⟨Rep.ker w, Rep.fromKer w ≫ Rep.snd .., ?_, fun a ha y => (e (W.toH _ y) a ha).imp fun n ⟨x, q⟩ => ⟨⟨(x, a ^ n • y), by rwa [mem, map_smul]⟩, rfl⟩⟩
  obtain ⟨V, _, _, _, _, a, b, g, l⟩ := free
  refine ⟨V, _, _, _, _, a, b, g, .trans (.trans (Rep.like_of_isoOn (Rep.fromKer w ≫ Rep.fst ..) fun x hx => ⟨?_, ?_⟩) L.like_H.symm) l⟩
  · refine (Mod.injOn_iff (Rep.fromKer w ≫ Rep.fst ..).mod).2 (fun x hx => ?_) x hx
    rintro ⟨⟨z, y⟩, h⟩ (rfl : z = 0)
    exact ((Mod.injOn_iff (K 0).toH.mod).1 (fun x hx => (W.isoOn_toH (K 0) _ x hx).1) x hx y (((mem ..).1 h).symm.trans (map_zero _))).imp
      fun s e => ⟨e.1, Subtype.ext (Prod.ext (smul_zero _) e.2)⟩
  · refine (Mod.surjOn_iff (Rep.fromKer w ≫ Rep.fst ..).mod).2 (fun x hx z => ?_) x hx
    exact ((Mod.surjOn_iff (K 0).toH.mod).1 (fun x hx => (W.isoOn_toH (K 0) _ x hx).2) x hx (v z)).imp
      fun s ⟨n, y, e⟩ => ⟨n, ⟨(s.val • z, y), (mem ..).2 ((map_smul ..).trans e.symm)⟩, rfl⟩

structure Chart (m : W.Form) (D : Finset σ) : Prop where
  irr : m.val ∈ W.irr
  depth : Depth P.A (p.ring m.val) fun i : {i // i ∉ D} => F.t i
  dep (l : σ) : p.ring m.val * F.t l ∈ Ideal.span (F.t '' ↑Dᶜ)

structure Tame (Z : P.Rep R) (J : ℤ) : Prop where
  row : ∀ j < J, (F.row Z j).IsSheaf
  solved {m : W.Form} {D : Finset σ} : F.Chart m D → ∀ g, J ≤ F.ν g + #Dᶜ → Solved D Z.toMod (p.form m) F.t F.τ g

variable (p R) in
def pulled : Submodule ℝ (ClassSpace P R) := .span ℝ {x | ∃ d a, ClassSpace.twist d (ClassSpace.pull p a) = x}

structure Block (L : P.Rep R) (j J : ℤ) : Prop extends F.Tame L J where
  low : F.Low L j
  sheaf : L.IsSheaf
  mem : L.cl ∈ pulled p R

inductive Resolved : P.Rep R → Prop
  | nil {Z : P.Rep R} : (∀ m D, F.Chart m D → ∀ z, z ∈ sat (p.ring m.val) (⊥ : Submodule P.A Z)) → Resolved Z
  | cons {L Z : P.Rep R} (f : L ⟶ Z) : L.IsSheaf → L.cl ∈ pulled p R → (∀ m D, F.Chart m D → ∀ z, z ∈ sat (p.ring m.val) f.hom.range) →
    Resolved (Rep.ker f) → Resolved Z

variable {F}

theorem Tame.mem_sat (h : F.Tame Z J) (c : F.Chart m D) {U : Submodule P.A Z} (low : ∀ d, F.ν d < J → ∀ z ∈ Z.deg d, z ∈ sat (p.ring m.val) U) (z : Z) :
    z ∈ sat (p.ring m.val) U := by
  suffices ∀ n : ℕ, ∀ d, F.ν d < J + n → ∀ z ∈ Z.deg d, z ∈ sat (p.ring m.val) U from
    Z.induction (fun d => this ((F.ν d - J).toNat + 1) d (by omega)) (fun _ _ => add_mem) z
  intro n
  induction n with
  | zero => simpa using low
  | succ n ih =>
    refine fun d l z hz => (lt_or_ge (F.ν d) J).elim (low d · z hz) fun l' => ?_
    exact (h.solved c (d - #Dᶜ • F.τ) (by simpa)).mem_sat F.mem (fun r => ih _ (by simp; omega)) hz

theorem Block.prod {l : ℤ} (h : F.Block L j J) (h' : F.Block L' l J) (le : j ≤ l) : F.Block (L.prod L') j J where
  row i hi := (Rep.Short.of_exact (F.rowMap (L.inl L') i) (F.rowMap (L.snd L') i)
    (p.pushMap_injective (u := Mod.twistMap (L.inl L').mod _) (LinearMap.inl_injective (R := P.A)))
    (p.pushMap_exact (u := Mod.twistMap (L.inl L').mod (i • F.τ)) (v := Mod.twistMap (L.snd L').mod _) (Exact.inl_snd (R := P.A)))
    (p.pushMap_surjective (u := Mod.twistMap (L.snd L').mod _) Prod.snd_surjective)).isSheaf₂ (h.row i hi) (h'.row i hi)
  solved c g l := (h.solved c g l).prod (h'.solved c g l)
  low d l _ hz := Prod.ext (h.low d l _ hz.1) (h'.low d (l.trans_le le) _ hz.2)
  sheaf := (L.short_prod L').isSheaf₂ h.sheaf h'.sheaf
  mem := ClassSpace.cl_prod h.sheaf h'.sheaf ▸ add_mem h.mem h'.mem

variable [W.IsSmooth]

variable (F) in
theorem block_ind (s : T.IsSheaf) (flat : W.FlatOn .univ T) (l : j < J) : F.Block (F.ind T j) j J := by
  have a : p.Acyclic .univ T.toMod := RightExact.acyclic_of_flatOn flat (Set.mapsTo_univ ..)
  refine ⟨⟨fun i _ => F.isSheaf_row_ind s flat j i, fun {m D} c g le x hx z => ?_⟩, F.low_ind T j, (s.pull p a).twist _,
    Submodule.subset_span ⟨_, T.cl, by rw [ClassSpace.pull_cl p s a, ClassSpace.twist_cl]⟩⟩
  have depth : Depth (p.Pull T) (p.ring m.val) fun i : {i // i ∉ D} => F.t i :=
    letI := p.ring.toAlgebra
    have : Module.Flat W.A (LocalizedModule (.powers m.val) T) := (flat_away_iff T.toMod (Ideal.le_radical c.irr)).2 (flat.mono (Set.subset_univ _))
    c.depth.tensor (A := W.A)
  obtain ⟨n, b, e⟩ := depth.exists_d_on (c := p.ring m.val • x) (fun U h => by rw [map_smul, Pi.smul_apply, z U h, smul_zero]) <| by
    refine p.pull_induction (M := T.toMod) (C := fun y => p.ring m.val • y ∈ multiples _ F.t Dᶜ) (hx Dᶜ) (fun d h b hb y _ e => ?_)
      fun _ _ a b => by rw [smul_add]; exact add_mem a b
    rw [smul_smul]
    exact Submodule.smul_mem_smul ((Ideal.span_le (I := Submodule.comap (LinearMap.mulLeft P.A (p.ring m.val)) (Ideal.span (F.t '' ↑Dᶜ)))).2 (Set.range_subset_iff.2 c.dep)
      (F.mem_span hb (by have := congr(F.ν $e); simp at this; omega))) trivial
  exact ⟨n + 1, b, fun U h => (e U h).trans (by rw [pow_succ, mul_smul]; rfl)⟩

theorem exists_step (u : T ⟶ F.row Z j) (onto : ∀ a ∈ W.irr, ∀ y, y ∈ sat a u.hom.range) : ∃ f : F.ind T j ⟶ Z, (∀ y, f (p.toPull T y) = F.out (u y)) ∧
    ∀ a ∈ W.irr, ∀ d, F.ν d = j → ∀ z ∈ Z.deg d, z ∈ sat (p.ring a) f.hom.range := by
  refine (F.exists_desc u).imp fun f e => ⟨e, fun a ha d q z hz => ?_⟩
  obtain ⟨y, rfl⟩ := F.exists_out q hz
  exact (onto a ha y).imp fun n ⟨x, h⟩ => ⟨_, (e x).trans (by rw [← map_pow, ← map_smulₛₗ, ← h])⟩

theorem Tame.exists_block (h : F.Tame Z J) (low : F.Low Z j) (l : j < J) (s : T.IsSheaf) (flat : W.FlatOn .univ T) (u : T ⟶ F.row Z j)
    (onto : ∀ a ∈ W.irr, ∀ y, y ∈ sat a u.hom.range) :
    ∃ (L : P.Rep R) (f : L ⟶ Z) (e : T ⟶ F.row L j), F.Block L j J ∧ F.Onto f J ∧ Bijective e.hom ∧ ∀ y, f (F.out (e y)) = F.out (u y) := by
  suffices ∀ i, j + 1 ≤ i → i ≤ J → ∃ (L : P.Rep R) (f : L ⟶ Z) (e : T ⟶ F.row L j), F.Block L j J ∧ F.Onto f i ∧ Bijective e.hom ∧
    ∀ y, f (F.out (e y)) = F.out (u y) from this J l le_rfl
  refine Int.leInduction (fun _ => ?_) fun i ji ih iJ => ?_
  · obtain ⟨f, q, o⟩ := exists_step u onto
    obtain ⟨e, b, he⟩ := F.exists_unit T j
    exact ⟨_, f, e, F.block_ind s flat l, fun a ha d l z hz => (Int.le_of_lt_add_one l).lt_or_eq.elim (fun l => low d l z hz ▸ zero_mem _) (o a ha d · z hz),
      b, fun y => he y ▸ q y⟩
  obtain ⟨L, f, e, B, o, b, q⟩ := ih (by omega)
  obtain ⟨T', u', free, onto⟩ := exists_cover (h.row i iJ)
  obtain ⟨f', -, o'⟩ := exists_step u' onto
  have B' := F.block_ind free.isSheaf ((exists_flat W R).choose_spec _ (free.syzygy _)) (j := i) iJ
  generalize F.ind T' i = L' at *
  refine ⟨_, Rep.copair f f', e ≫ F.rowMap (L.inl L') j, B.prod B' (by omega), fun a ha d l z hz => ?_,
    (F.bijective_rowMap (f := L.inl L') (LinearMap.inl_injective (R := P.A)) fun d e z hz => ⟨z.1, Prod.ext rfl (B'.low d (by omega) _ hz.2).symm⟩).comp b,
    fun y => (congrArg (Rep.copair f f').hom (F.out_rowMap (L.inl L') (e y))).trans (by simp [q, Variety.Rep.Hom.hom])⟩
  obtain l | l := (Int.le_of_lt_add_one l).lt_or_eq
  · exact (o a ha d l z hz).imp fun _ ⟨x, e⟩ => ⟨(x, 0), by simpa [Variety.Rep.Hom.hom]⟩
  · exact (o' a ha d l z hz).imp fun _ ⟨x, e⟩ => ⟨(0, x), by simpa [Variety.Rep.Hom.hom]⟩

theorem Tame.resolved (h : F.Tame Z J) (low : F.Low Z j) (l : j ≤ J) : F.Resolved Z := by
  obtain ⟨n, e⟩ := Int.le.dest l
  induction n generalizing Z j with
  | zero => exact .nil fun m D c => h.mem_sat c fun d l z hz => low d (by omega) z hz ▸ zero_mem _
  | succ n ih =>
    have lt : j < J := by omega
    have step {L Z : P.Rep R} {f : L ⟶ Z} (h : F.Tame Z J) (B : F.Block L j J) (o : F.Onto f J)
        (H : F.Tame (Rep.ker f) J → F.Low (Rep.ker f) j → F.Resolved (Rep.ker f)) : F.Resolved Z :=
      have onto m D (c : F.Chart m D) := h.mem_sat c (o _ c.irr)
      .cons f B.sheaf B.mem onto <| H ⟨fun i l => (o.short l).isSheaf₁ (B.row i l) (h.row i l),
        fun c g l => (B.solved c g l).ker F.mem (onto _ _ c) fun r => h.solved c _ (by simpa)⟩ fun d l z hz => Subtype.ext (B.low d l z.1 hz)
    obtain ⟨d, flat⟩ := exists_flat W R
    obtain ⟨a, b, q, s⟩ : ∃ a b, a + b = d ∧ (F.row Z j).Syzygy a := ⟨0, d, by simp, h.row j lt⟩
    induction b generalizing a Z with
    | zero =>
      obtain ⟨L, f, e, B, o, b, he⟩ := h.exists_block low lt s.isSheaf (flat _ (q ▸ s)) (𝟙 _) fun _ _ y => le_sat ⟨y, rfl⟩
      refine step h B o fun h low => ih (j := j + 1) h (fun d l z hz => (Int.le_of_lt_add_one l).lt_or_eq.elim (low d · z hz) fun q => ?_) lt (by omega)
      obtain ⟨y, hy⟩ := b.2.exists.1 (F.exists_out (Z := L) q hz)
      obtain rfl : y = 0 := F.out_injective ((he y).symm.trans (by rw [hy, map_zero]; exact z.2))
      exact Subtype.ext (by simpa using hy.symm)
    | succ b ih =>
      obtain ⟨T, u, free, onto⟩ := exists_cover s.isSheaf
      obtain ⟨L, f, e, B, o, b, -⟩ := h.exists_block low lt free.isSheaf (flat _ (free.syzygy _)) u onto
      exact step h B o fun h low => ih h low (a + 1) (by omega) ⟨T, _, (o.short lt).congr (.refl _) (Rep.like_of_bijective e b).symm (.refl _), free, s⟩

variable (F) in
theorem exists_rows {E : P.Rep R} (s : E.IsSheaf) : ∃ j : ℤ, (∀ i ≥ j, (F.row (E.H 0) i).IsSheaf) ∧
    ∀ m : W.Form, m.val ∈ W.irr → ∀ g, j ≤ F.ν g → Solved ∅ (E.H 0).toMod (p.form m) F.t F.τ g := by
  obtain ⟨a, ample⟩ := (F.relProj.eventually_ample W.ample_pol (g := F.τ) (by simp)).exists
  obtain ⟨h, g, hh, r⟩ := s
  obtain ⟨j, H⟩ := eventually_atTop.1 <| (eventually_all_finset (Iic (Fintype.card σ))).2 fun i _ =>
    Rep.eventually_regularFrom hh ample (.inl (W.generated_pol.comap p)) g (i • F.τ)
  replace H n l i (hi : i ≤ Fintype.card σ) := H n l i (mem_Iic.2 hi) R E r
  refine ⟨j, fun i l => ?_, ?_⟩
  · lift i to ℕ using by omega
    obtain ⟨e, b⟩ := exists_twist_H E ((i : ℤ) • F.τ)
    refine (Rep.like_of_bijective (Rep.pushMap e p) ⟨p.pushMap_injective (u := e.mod) b.1, p.pushMap_surjective (u := e.mod) b.2⟩).isSheaf <|
      ClassSpace.isSheaf_push p W.polarises_pol (g := i • a • W.pol) (Rep.regularFrom_twist.2 ?_)
    convert H i (by omega) 0 (by simp) using 1
    simp only [map_nsmul]; module
  replace H n l i hi r : (E.H 0).toMod.Good _ := (H n l i hi r).good
  generalize (E.H 0).toMod = M at H ⊢
  intro m irr g l c hc z
  obtain ⟨e, he⟩ := F.split g
  lift F.ν g to ℕ using by omega with n hn
  obtain ⟨r, b, q⟩ : m.val ∈ (Ideal.comap p.ring ((Koszul.d F.t).range.comap (LinearMap.toSpanSingleton P.A _ c))).radical := by
    refine (Ideal.radical_eq_sInf _).ge (Ideal.mem_sInf.2 fun I ⟨le, _⟩ => by_contra fun not => ?_)
    obtain ⟨r, s, hs, no⟩ := (W.ample_pol (.of I fun h => not (h irr)) (n • a • W.pol - e)).exists
    refine no ((mem_core hs).2 (le (exists_d_of_good F.mem F.irr_le (M := M) (g := p.deg (n • a • W.pol - e + r • W.pol) + g) (c := p.ring s • c)
      (fun i hi => ?_) (fun T => Mod.smul_mem' _ (p.map_mem hs) (hc T) (add_assoc ..).symm) ?_)))
    · convert H n (by omega) i hi r using 1
      simp only [← he, map_nsmul, map_add, map_sub]; module
    · rw [map_smul, show Koszul.d F.t c = 0 from funext fun T => z T (by simp), smul_zero]
  exact ⟨r, b, fun T _ => by simp [q]⟩

variable (F) in
theorem exists_resolved {E : P.Rep R} (s : E.IsSheaf) : ∃ Z : P.Rep R, E.Like Z ∧ F.Resolved Z := by
  obtain ⟨j, rows, solved⟩ := F.exists_rows s
  have like := E.like_H
  generalize E.H 0 = M at *
  let U := M.spanDeg {d | j ≤ F.ν d}
  have act r : U ≤ U.comap (M.act r) := Mod.spanDeg_le.2 fun d l z h => Mod.mem_spanDeg (M.act_mem r h) l
  have low : F.Low (M.sub U act) j := fun d l z hz => Subtype.ext <| (M.proj_of_mem hz).symm.trans <| by
    obtain ⟨n, a, v, e⟩ := Submodule.mem_span_set'.1 z.2
    refine (congrArg _ e.symm).trans ((map_sum ..).trans (sum_eq_zero fun i _ => ?_))
    obtain ⟨g, (le : j ≤ _), h⟩ := (v i).2
    rw [M.proj_smul_right h, F.eq_zero (P.O.proj_mem (d - g) (a i)) (by simp; omega), zero_smul]
  obtain ⟨a, ample⟩ := (F.relProj.eventually_ample W.ample_pol (g := F.τ) (by simp)).exists
  refine ⟨M.sub U act, like.trans (Rep.like_of_ray (M.incl U act) ample (g := j • F.τ) fun n => ⟨Rep.part_injective Subtype.val_injective _,
    fun z => ⟨⟨⟨z.1, Mod.mem_spanDeg z.2 (by simp)⟩, z.2⟩, rfl⟩⟩).symm, Tame.resolved (J := j + Fintype.card σ) ⟨fun i _ => ?_, ?_⟩ low (by omega)⟩
  · obtain l | l := lt_or_ge i j
    · refine Rep.isSheaf_of_null fun y => ?_
      rw [(injective_iff_map_eq_zero _).1 F.out_injective y (F.out_mem_of (U := ⊥) (fun d e => low d (e ▸ l)) y)]
      exact zero_mem _
    · exact (Rep.like_of_bijective _ (F.bijective_rowMap (f := M.incl U act) Subtype.val_injective
        fun d e z h => ⟨⟨z, Mod.mem_spanDeg h (l.trans e.ge)⟩, rfl⟩)).symm.isSheaf (rows i l)
  intro m D c g l x hx z
  have le : j ≤ F.ν g := by have := card_le_univ Dᶜ; omega
  have val (c : Finset σ → U) (T) : Koszul.d F.t (fun V => (c V).1) T = (Koszul.d F.t c T).1 := congr($(Koszul.d_comp F.t U.subtype c) T)
  obtain ⟨n, b, hb, e⟩ := (solved_of_empty F.mem (m := p.form m) (g := g) c.dep (solved m c.irr _ (by simpa))).graded F.mem (c := fun T => (x T).1) hx
    fun T h => (val x T).trans congr(($(z T h)).1)
  exact ⟨n, fun T => ⟨b T, Mod.mem_spanDeg (hb T) (by simp; omega)⟩, fun T h => Subtype.ext ((val _ T).symm.trans (e T h))⟩

end GaussianCohomology.Spread.Fibred
