import Gln.GaussianModel.Arakelov.ThetaMultipliers.KanExtension.ToricExtension

noncomputable section
namespace Arakelov.Theta
open Finset Filter Topology

variable {G A C Λ σ ι : Type} [AddCommGroup G] [Ring A] [CommRing C] [Ring Λ] {𝒜 : Graded G A} {𝒞 : Graded G C} [Fintype σ]

def Generates (𝒜 : Graded G A) (y : σ → A) (u e : G) : Prop := ∀ f ∈ 𝒜.deg e, ∃ g : σ → A, (∀ j, g j ∈ 𝒜.deg (e - u)) ∧ ∑ j, g j * y j = f

namespace Into
variable (φ : 𝒞 →ᵍ 𝒜)

structure Presents (y : σ → C) (u e : G) : Prop where
  mem (j) : y j ∈ 𝒞.deg u
  generates : Generates 𝒜 (φ <| y ·) u e
  relations {g : σ → A} : (∀ j, g j ∈ 𝒜.deg (e - u)) → ∑ j, g j * φ (y j) = 0 →
    g ∈ AddSubgroup.closure {g | ∃ d, ∃ f ∈ 𝒜.deg d, ∃ s : σ → C, (∀ j, s j ∈ 𝒞.deg (e - u - d)) ∧ ∑ j, s j * y j = 0 ∧ (fun j => f * φ (s j)) = g}

def Reduces (D : Set G) (e u : G) : Prop := ∃ (σ : Type) (_ : Fintype σ) (y : σ → C), φ.Presents y u e ∧
  ∀ d ∈ D, Generates 𝒞 y u (e - d) ∨ d - u ∈ D ∧ Generates 𝒜 (φ <| y ·) u d

inductive Reaches (D : Set G) : G → Prop
  | mem {e} : e ∈ D → Reaches D e
  | empty {e} : 𝒜.deg e = ⊥ → (∀ d ∈ D, 𝒞.deg (e - d) = ⊥) → Reaches D e
  | step {e u} : φ.Reduces D e u → Reaches D (e - u) → Reaches D e

variable {φ} {D : Set G} {a e u : G}

theorem Reaches.generate (h : φ.Reaches D e) : 𝒜.deg e ≤ .closure {g | ∃ d ∈ D, ∃ f ∈ 𝒜.deg d, ∃ t ∈ 𝒞.deg (e - d), f * φ t = g} := by
  induction h with
  | mem h => exact fun f m => AddSubgroup.subset_closure ⟨_, h, f, m, 1, Graded.cast 𝒞.one_mem, by simp⟩
  | empty h => simp [h]
  | step h _ ih =>
    obtain ⟨σ, _, y, p, -⟩ := h
    intro f m
    obtain ⟨g, k, rfl⟩ := p.generates f m
    refine sum_mem fun j _ => (AddSubgroup.mem_comap (f := .mulRight (φ (y j)))).1 ((AddSubgroup.closure_le _).2 ?_ (ih (k j)))
    rintro _ ⟨d, h, f, m, t, k, rfl⟩
    exact AddSubgroup.subset_closure ⟨d, h, f, m, _, Graded.mul_mem k (p.mem j), by simp [mul_assoc]⟩

theorem IsLinear.extend {V : 𝒞.Mod Λ} {F} (h : φ.IsLinear V a D F) (reach : ∀ e, φ.Reaches D e) :
    ∃ F', φ.IsLinear V a .univ F' ∧ ∀ b, b - a ∈ D → ∀ f ∈ 𝒜.deg (b - a), F' b f = F b f := by
  let Γ (c) : AddSubgroup (A × V c) := .closure {p | ∃ b, b - a ∈ D ∧ ∃ f ∈ 𝒜.deg (b - a), ∃ t ∈ 𝒞.deg (c - b), (f * φ t, V.act b c t (F b f)) = p}
  let act (b c t) : A × V b →+ A × V c := .prodMap (.mulRight (φ t)) (V.act b c t).toAddMonoidHom
  have gen {b c f t} (p : b - a ∈ D) (q : f ∈ 𝒜.deg (b - a)) (m : t ∈ 𝒞.deg (c - b)) : act b c t (f, F b f) ∈ Γ c := AddSubgroup.subset_closure ⟨b, p, f, q, t, m, rfl⟩
  have comp {b c d s t} (p : s ∈ 𝒞.deg (c - b)) (q : t ∈ 𝒞.deg (d - c)) (x) : act c d t (act b c s x) = act b d (s * t) x := Prod.ext (by simp [act, mul_assoc]) (V.act_act p q _)
  have mul {b c t} (m : t ∈ 𝒞.deg (c - b)) : Γ b ≤ (Γ c).comap (act b c t) := (AddSubgroup.closure_le _).2 <| by
    rintro _ ⟨d, p, f, q, s, k, rfl⟩; exact Set.mem_of_eq_of_mem (s := Γ c) (comp k m (f, F d f)) (gen p q (Graded.mul_mem k m))
  have total (b) : 𝒜.deg (b - a) ≤ (Γ b).map (.fst ..) := (reach _).generate.trans <| (AddSubgroup.closure_le _).2 <| by
    rintro _ ⟨d, p, f, q, t, m, rfl⟩; exact ⟨_, gen (b := a + d) (by simpa) (Graded.cast q) (Graded.cast m), rfl⟩
  have single (e) (r : φ.Reaches D e) : ∀ b, b - a = e → ∀ x ∈ Γ b, x.1 = 0 → x.2 = 0 := by
    induction r with
    | mem l =>
      rintro b rfl x m z
      let L : 𝒜.deg (b - a) →+ V b := .mk' (F b ·) fun f g => h.add l f.2 g.2
      obtain ⟨f, rfl⟩ := (AddSubgroup.closure_le ((𝒜.deg _).subtype.prod L).range).2 (by
        rintro _ ⟨d, p, f, q, s, k, rfl⟩; exact ⟨⟨_, Graded.mul_mem q (φ.mem k)⟩, congrArg (Prod.mk _) (h.mul p l q k)⟩) m
      exact (congrArg L (Subtype.ext z : f = 0)).trans L.map_zero
    | empty _ l =>
      rintro b rfl x m -
      exact congrArg Prod.snd (AddSubgroup.mem_bot.1 ((AddSubgroup.closure_le ⊥).2 (by
        rintro _ ⟨d, p, f, -, s, k, rfl⟩; simp [AddSubgroup.mem_bot.1 ((l _ p).le (Graded.cast k))]) m))
    | @step _ u r _ ih =>
      obtain ⟨σ, _, y, p, split⟩ := r
      rintro b rfl x m z
      have my (j) : y j ∈ 𝒞.deg (b - (b - u)) := Graded.cast (p.mem j)
      let L : (σ → A × V (b - u)) →+ A × V b := .mk' (fun v => ∑ j, act _ b (y j) (v j)) (by simp [sum_add_distrib])
      have key {d} {s : σ → C} (k : ∀ j, s j ∈ 𝒞.deg (b - u - d)) (x) : L (fun j => act d _ (s j) x) = act d b (∑ j, s j * y j) x :=
        (sum_congr rfl fun j _ => comp (k j) (my j) x).trans (Prod.ext (by simp [act, Prod.fst_sum, mul_sum])
          (Prod.snd_sum.trans (V.act_sum (fun j _ => Graded.mul_mem (k j) (my j)) _).symm))
      obtain ⟨v, k, rfl⟩ := (AddSubgroup.closure_le ((AddSubgroup.pi .univ fun _ => Γ (b - u)).map L)).2 (by
        rintro _ ⟨d, l, f, q, t, k, rfl⟩
        obtain o | ⟨l', o⟩ := split _ l
        · obtain ⟨s, m, rfl⟩ := o t (Graded.cast k)
          exact ⟨_, fun j _ => gen l q (Graded.cast (m j)), key (Graded.cast <| m ·) (f, F d f)⟩
        obtain ⟨g, m, rfl⟩ := o f q
        rw [sub_right_comm] at l' m
        have n (j) : y j ∈ 𝒞.deg (d - (d - u)) := Graded.cast (p.mem j)
        have := map_sum (AddMonoidHom.mk' (fun f : 𝒜.deg (d - a) => act d b t (f, F d f)) fun f g => by simp [← map_add, h.add l f.2 g.2])
          (fun j => ⟨_, Graded.mul_mem (m j) (φ.mem (n j))⟩) univ
        simp only [AddMonoidHom.mk'_apply, AddSubgroup.val_finsetSum] at this
        refine ⟨_, fun j _ => gen l' (m j) (Graded.cast k), .trans (sum_congr rfl fun j _ => ?_) this.symm⟩
        rw [comp (Graded.cast k) (my j), mul_comm, ← comp (n j) k, h.mul l' l (m j) (n j)]; rfl) m
      have deg (j) : (v j).1 ∈ 𝒜.deg (b - a - u) := (AddSubgroup.closure_le ((𝒜.deg (b - a - u)).comap (.fst A (V (b - u))))).2 (by
        rintro _ ⟨d, -, f, q, t, k, rfl⟩; exact Graded.mul_mem q (φ.mem k)) (k j trivial)
      obtain ⟨w, ⟨o, (e : L w = 0)⟩, same⟩ := (AddSubgroup.closure_le (((AddSubgroup.pi .univ fun _ => Γ (b - u)) ⊓ L.ker).map ((AddMonoidHom.fst ..).compLeft σ))).2 (by
        rintro _ ⟨d, f, q, s, m, z, rfl⟩
        obtain ⟨x, k, rfl⟩ := total (a + d) (Graded.cast q)
        exact ⟨_, ⟨fun j _ => mul (Graded.cast (m j)) k, (key (Graded.cast <| m ·) x).trans (by simp [z, act, Prod.ext_iff])⟩, rfl⟩) (p.relations deg (Prod.fst_sum.symm.trans z))
      rw [← show w = v from funext fun j => Prod.ext (congrFun same j) (sub_eq_zero.1 (ih _ (sub_right_comm ..) _ (sub_mem (o j trivial) (k j trivial))
        (sub_eq_zero.2 (congrFun same j)))), e]; rfl
  have this (b f) : ∃ v, f ∈ 𝒜.deg (b - a) → (f, v) ∈ Γ b := by
    by_cases m : f ∈ 𝒜.deg (b - a)
    exacts [have ⟨x, k, e⟩ := total b m; ⟨x.2, fun _ => e ▸ k⟩, ⟨0, (absurd · m)⟩]
  choose F' k using this
  have eq {b f v} (m : f ∈ 𝒜.deg (b - a)) (l : (f, v) ∈ Γ b) : F' b f = v := sub_eq_zero.1 (single _ (reach _) b rfl _ (sub_mem (k b f m) l) (sub_self _))
  exact ⟨F', ⟨fun _ p q => eq (add_mem p q) (add_mem (k _ _ p) (k _ _ q)), fun _ _ p q => eq (Graded.mul_mem p (φ.mem q)) (mul q (k _ _ p))⟩,
    fun b l f m => eq m (by simpa [act] using gen (c := b) l m (Graded.cast 𝒞.one_mem))⟩

variable (p : ι → G →+ ℝ)

def _root_.Arakelov.Theta.box (δ : ℝ) : Set G := {d | ∀ i, 0 ≤ p i d ∧ p i d ≤ δ}

def _root_.Arakelov.Theta.narrow : Filter G := ⨅ i, (𝓝[≥] 0).comap (p i)

theorem _root_.Arakelov.Theta.box_mem [Finite ι] {δ} (h : 0 < δ) : box p δ ∈ narrow p :=
  eventually_all.2 fun i => mem_iInf_of_mem i (preimage_mem_comap (Icc_mem_nhdsGE h))

theorem isNarrow [Fintype ι] (central : ∀ t f, Commute (φ t) f) (neg : ∀ i e, p i e < 0 → 𝒜.deg e = ⊥ ∧ 𝒞.deg e = ⊥)
    (lower : ∀ i, ∀ᶠ δ in 𝓝[>] 0, ∃ ε > 0, ∀ e, (∀ k, 0 ≤ p k e) → δ < p i e → ∃ u, ε ≤ p i u ∧ (∀ k, 0 ≤ p k u) ∧ φ.Reduces (box p δ) e u) :
    φ.IsNarrow (narrow p) := by
  have key {U} (h : U ∈ narrow p) : ∃ δ > 0, box p δ ⊆ U ∧ ∀ e, φ.Reaches (box p δ) e := by
    obtain ⟨s, m, rfl⟩ := (mem_iInf_of_finite _).1 h
    have this (i) : ∀ᶠ δ in 𝓝[>] 0, box p δ ⊆ s i := by
      obtain ⟨b, pos, l⟩ := ((nhdsGE_basis_Icc (a := (0 : ℝ))).comap (p i)).mem_iff.1 (m i)
      exact mem_of_superset (Ioo_mem_nhdsGT pos) fun δ k d h => l ⟨(h i).1, (h i).2.trans k.2.le⟩
    obtain ⟨δ, pos, l, lower⟩ := (eventually_mem_nhdsWithin.and ((eventually_all.2 this).and (eventually_all.2 lower))).exists
    choose ε k lower using lower
    refine ⟨δ, pos, Set.subset_iInter l, fun e => ?_⟩
    induction e using (measure fun e => ∑ i, ⌈p i e / ε i⌉₊).wf.induction with | _ e ih
    by_cases! n : ∃ i, p i e < 0
    · obtain ⟨i, n⟩ := n; exact .empty (neg i e n).1 fun d h => (neg i _ (by rw [map_sub]; linarith [(h i).1])).2
    by_cases! b : ∀ i, p i e ≤ δ
    · exact .mem fun i => ⟨n i, b i⟩
    obtain ⟨i, b⟩ := b
    obtain ⟨u, x, y, r⟩ := lower i e n b
    refine .step r (ih _ (sum_lt_sum (fun j _ => Nat.ceil_mono (div_le_div_of_nonneg_right (by simp [y]) (k j).le)) ⟨i, mem_univ i, ?_⟩))
    refine (Nat.ceil_mono (b := p i e / ε i - 1) (by rw [map_sub, sub_div]; gcongr; exact (one_le_div (k i)).2 x)).trans_lt ?_
    simpa using div_pos (pos.trans b) (k i)
  refine ⟨central, le_iInf fun i => tendsto_iff_comap.1 (by simpa [Tendsto] using pure_le_nhdsWithin (Set.self_mem_Ici (a := (0 : ℝ)))), tendsto_iInf.2 fun i => ?_,
    fun h e => ?_, fun h _ _ _ _ _ k => ?_⟩
  · have t := tendsto_nhdsWithin_iff.1 (tendsto_iff_comap.2 (iInf_le _ i : narrow p ≤ _))
    exact tendsto_comap_iff.2 (tendsto_nhdsWithin_iff.2 ⟨by simpa [Function.comp_def, narrow] using (t.1.comp tendsto_fst).add (t.1.comp tendsto_snd),
      (t.2.prod_mk t.2).mono fun _ h => by simpa using add_nonneg h.1 h.2⟩)
  · obtain ⟨δ, -, l, r⟩ := key h
    exact (r e).generate.trans (AddSubgroup.closure_mono fun _ ⟨d, m, h⟩ => ⟨d, l m, h⟩)
  obtain ⟨δ, pos, l, r⟩ := key h
  exact (IsLinear.extend ⟨(k.add <| l ·), fun a b => k.mul (l a) (l b)⟩ r).imp fun _ h => ⟨h.1, mem_of_superset (box_mem p pos) fun _ m b e => h.2 b (e ▸ m)⟩

end Into

open RamanujanBound.Koszul (sign)
open GaussianVarieties.Jets (kos kos_apply kos_kos)
variable [LinearOrder σ] {u e : G} {d : Finset σ → G}

theorem exists_boundary {y : σ → A} (m : ∀ j, y j ∈ 𝒜.deg u) (k : ∀ U, d U = e - #Uᶜ • u) (h : 𝒜.self.KoszulExact y d) {z : Finset σ → A}
    (p : ∀ U, z U ∈ 𝒜.deg (e - #Uᶜ • u)) (q : ∀ U, ∑ j ∈ U, sign j U • (z (U.erase j) * y j) = 0) :
    ∃ w : Finset σ → A, (∀ U, w U ∈ 𝒜.deg (e - #Uᶜ • u)) ∧ ∀ U, ∑ j ∈ U, sign j U • (w (U.erase j) * y j) = z U := by
  have this (z U) : (𝒜.self.koszul y d z U).1 = ∑ j ∈ U, sign j U • ((z (U.erase j)).1 * y j) := by
    rw [Graded.Mod.koszul_apply, AddSubgroup.val_finsetSum]
    refine sum_congr rfl fun j l => ?_
    simp only [dite_eq_left (Graded.cast (b := d U - d (U.erase j)) (m j) (by simp [k, l, add_smul]))]; rfl
  obtain ⟨w, o⟩ := h (x := fun U => ⟨z U, k U ▸ p U⟩) (funext fun U => Subtype.ext ((this ..).trans (q U)))
  exact ⟨(w · |>.1), fun U => k U ▸ (w U).2, fun U => by rw [← this, o]⟩

theorem generates_of_koszul {y : σ → A} (m : ∀ j, y j ∈ 𝒜.deg u) (k : ∀ U, d U = e - #Uᶜ • u) (h : 𝒜.self.KoszulExact y d) : Generates 𝒜 y u e := fun f l => by
  obtain ⟨w, p, q⟩ := exists_boundary m k h (z := Pi.single univ f) (fun U => by obtain rfl | n := eq_or_ne U univ <;> simp [*])
    fun U => sum_eq_zero fun j _ => by rw [Pi.single_eq_of_ne (ne_of_mem_of_not_mem' (mem_univ j) (notMem_erase j U)).symm]; simp
  exact ⟨fun j => sign j univ • w (univ.erase j), fun j => zsmul_mem (by simpa using p (univ.erase j)) _, by simpa [mul_assoc] using q univ⟩

theorem Into.presents_of_koszul (φ : 𝒞 →ᵍ 𝒜) {y : σ → C} (m : ∀ j, y j ∈ 𝒞.deg u) (k : ∀ U, d U = e - #Uᶜ • u) (h : 𝒜.self.KoszulExact (φ <| y ·) d) :
    φ.Presents y u e := by
  refine ⟨m, generates_of_koszul (φ.mem <| m ·) k h, fun {g} l z => ?_⟩
  have sq (j : σ) (U) : sign j U * sign j U = 1 := prod_mul_distrib.symm.trans (prod_eq_one fun _ _ => by split_ifs <;> rfl)
  obtain ⟨w, p, q⟩ := exists_boundary (φ.mem <| m ·) k h (z := fun U => ∑ j, if Uᶜ = {j} then sign j univ • g j else 0)
    (fun U => sum_mem fun j _ => ite_mem.2 ⟨fun e => zsmul_mem (by simpa [e] using l j) _, fun _ => zero_mem _⟩) fun U => by
      obtain rfl | n := eq_or_ne U univ
      · simpa [-zsmul_eq_mul, smul_smul, sq, smul_mul_assoc] using z
      exact sum_eq_zero fun j o => by rw [sum_eq_zero fun i _ => ite_eq_right (by simp [Finset.ext_iff] at n ⊢; grind)]; simp
  let s (V) := kos (fun j => LinearMap.mulRight ℤ (y j)) (Pi.single V 1)
  refine Set.mem_of_eq_of_mem (funext fun j => ?_) (AddSubgroup.sum_mem _ (t := univ) fun V _ => AddSubgroup.subset_closure
    ⟨_, w V, p V, fun j => sign j univ • s V (univ.erase j), fun j => zsmul_mem ?_ _, ?_, rfl⟩)
  · have := congr(sign j univ • $(q (univ.erase j)))
    simpa [s, kos_apply, -zsmul_eq_mul, -sum_erase_eq_sub, smul_smul, sq, mul_sum, smul_sum, Pi.single_apply, apply_ite φ.ring, mul_smul_comm, sum_comm (t := univ.erase j)] using this.symm
  · simp only [s, kos_apply, LinearMap.mulRight_apply, Pi.single_apply, ite_mul, one_mul, zero_mul]
    exact sum_mem fun i o => zsmul_mem (ite_mem.2 ⟨fun e => Graded.cast (m i) (by simp [← e, (mem_erase.1 o).1, two_smul]), fun _ => zero_mem _⟩) _
  · exact .trans (by rw [kos_apply]; simp [s, mul_assoc]) (congrFun (kos_kos (x := fun j => LinearMap.mulRight ℤ (y j))
      (fun _ _ => LinearMap.ext fun _ => mul_right_comm ..) (Pi.single V 1)) univ)

end Arakelov.Theta
