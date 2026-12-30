import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.MultipleCovers.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Boxes.FreeLattice

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace FormsAsCovers.Summit.Far.Double

open Grand.Limit Diagonal Diagonal.PartialClassEmbedding Diagonal.PartialClassEmbedding.Test Finset
open scoped ENNReal NNReal

local notation "𝔤" => Grand.ParametrisedFamilies.gauge _

variable {P ι κ : Type} [Divisors P] {d : ℕ} {X : Model P d} {h : (convex P).Convex} {A : Native X} [Fintype ι] [DecidableEq ι] {J : Finset ι}
  {φ : ι → Module.End A.R A.N} {G a c : Deg h} {Γ Z : Deg h → A.Sub} {η ζ m : ℝ≥0} {x y δ : ℝ} {T : Test (X.self.all.axes h)} {b N K j : ℕ}

local notation "𝐡" => Tests.Space.polar h

section

variable {R M : Type} [Ring R] [AddCommGroup M] [Module R M] {U V : Submodule R M} {φ : ι → Module.End R M}

theorem mem_along {v} : v ∈ along J U ↔ (∀ i, v i ∈ U) ∧ ∀ i ∉ J, v i = 0 := by
  simp only [along, Submodule.mem_pi, ← forall_and]
  exact forall_congr' fun i => by split <;> simp +contextual [*]

theorem along_mono (l : U ≤ V) : along J U ≤ along J V := fun _ m => mem_along.2 ((mem_along.1 m).imp_left fun k i => l (k i))

theorem single_mem {i v} (m : i ∈ J) (k : v ∈ U) : Pi.single i v ∈ along J U :=
  mem_along.2 ⟨fun j => by rw [Pi.single_apply]; split <;> simp [k], fun _ n => Pi.single_eq_of_ne (ne_of_mem_of_not_mem m n).symm _⟩

theorem gauge_along [RamanujanBound.BigLength R] (J : Finset ι) (U V : Submodule R M) : 𝔤 (along J U) (along J V) = #J * 𝔤 U V := by
  rw [along, along, QuaternionForms.Gauge.pi, ← nsmul_eq_mul, ← sum_const, ← Fintype.sum_ite_mem J]
  exact sum_congr rfl fun i _ => by split <;> simp

@[simp] theorem along_bot : along J (⊥ : Submodule R M) = ⊥ := by simp [along]

theorem total_apply (v) : total φ v = ∑ i, φ i (v i) := by simp [total]

@[simp] theorem total_single (i v) : total φ (Pi.single i v) = φ i v := by rw [total_apply, sum_eq_single i] <;> simp +contextual

end

theorem hom_power (s v i) : ((power ι A).action h).hom s v i = (A.action h).hom s (v i) :=
  congr($(((power ι A).action h).ext (f := (each ι A).comp (A.action h).hom) fun _ _ m => congrArg (each ι A) ((A.action h).hom_of m)) s v i).symm

theorem Repeats.of_central {s : ι → X.self.Ring} (top : A.Lattice Γ) (up : 0 ≤ G.1) (one : ∃ o ∈ J, s o = 1) (mem : ∀ i, s i ∈ X.self.all.sec G)
    (comm : ∀ i t, t * s i = s i * t) : Repeats J (fun i => A.y (X.self.fn (s i))) G Γ := by
  refine ⟨up, one.imp fun _ k => ⟨k.1, by simp [k.2]⟩, fun i t v => ?_, fun i a => top.maps _ (by simpa using mem i)⟩
  induction t using DirectSum.Decomposition.inductionOn (X.self.all.deg h) with
  | zero => simp
  | add _ _ p q => simp [p, q]
  | homogeneous t =>
    obtain ⟨t, m, e⟩ := Tests.Filtration.exists_of t.2
    simpa [← e, (A.action h).hom_of m] using congr(A.y (X.self.fn $(comm i t)) v).symm

namespace Repeats

variable (r : Repeats J φ G Γ) (top : A.Lattice Γ) (bot : A.Lattice Z)

include r

theorem total_le (a) : along J (Γ a) ≤ (Γ (a + G)).comap (total φ) :=
  fun v m => by rw [Submodule.mem_comap, total_apply]; exact sum_mem fun i _ => r.maps i a ((mem_along.1 m).1 i)

theorem joint_self : joint J φ G Γ Γ = (along J <| Γ ·) := funext fun a => inf_of_le_left (r.total_le a)

theorem twist (c) : Repeats J φ G fun a => Γ (a + c) := { r with maps i a := by simpa only [add_right_comm a G] using r.maps i (a + c) }

theorem gauge_le (V : A.Sub) (a) : 𝔤 (along J (Γ a) ⊓ V.comap (total φ)) (joint J φ G Γ Z a) ≤ 𝔤 (Γ (a + G) ⊓ V) (Z (a + G)) := by
  grw [joint, QuaternionForms.Gauge.inf_le_add, QuaternionForms.Gauge.eq_zero _ inf_le_left, zero_add, ← QuaternionForms.Gauge.map_left]
  exact QuaternionForms.Gauge.mono_left _ (Submodule.map_le_iff_le_comap.2 (inf_le_inf_right _ (r.total_le a)))

include top bot

theorem lattice : (power ι A).Lattice (joint J φ G Γ Z) := by
  refine ⟨fun a c s m v k => ⟨mem_along.2 ((mem_along.1 k.1).imp (fun p i => top.maps s m (p i)) fun p i n => by simp [p i n]), ?_⟩, fun a => ?_⟩
  · have e i w := (A.action h).hom_of m ▸ r.comm i (X.self.all.of (c - a) s) w
    simp only [RingHom.comp_apply] at e
    simpa [total_apply, e] using bot.maps (a := a + G) (b := c + G) s (by rwa [add_sub_add_right_eq_sub]) k.2
  refine ne_top_of_le_ne_top ?_ (QuaternionForms.Gauge.mono _ inf_le_left (along_bot (J := J)).le)
  exact (gauge_along ..).trans_ne (ENNReal.mul_ne_top (by simp) (top.finite a))

variable [NeZero d] (plain : T.IsPlain) (le : Z ≤ Γ)

include plain le

set_option maxHeartbeats 1000000 in
theorem has (u : T.Has (A.action h).hom (next d b) Γ η x) (v : T.Has (A.action h).hom (next d b) Z η y) (few : #J ≤ j)
    (lasts : ∀ n ≤ next d b, Lasts Γ Z G (n • 𝐡) η) : T.Has ((power ι A).action h).hom b (joint J φ G Γ Z) (next d b * (j * (η + η))) ((#J - 1) * x + y) := by
  obtain ⟨o, mem, one⟩ := r.one
  obtain ⟨k, e, card, last, inside, inj, onto⟩ : ∃ (k : ℕ) (e : ℕ → ι), k + 1 = #J ∧ e k = o ∧ (∀ i < k, e i ∈ J.erase o) ∧ (∀ i < k, ∀ l < i, e l ≠ e i) ∧
      ∀ t ∈ J.erase o, ∃ i < k, e i = t := by
    refine ⟨(J.erase o).toList.length, ((J.erase o).toList.getD · o), by rw [length_toList, card_erase_add_one mem], List.getD_eq_default _ _ le_rfl,
      fun i l => ?_, fun i p l q => ?_, fun t m => ?_⟩ <;> dsimp only
    · rw [List.getD_eq_getElem _ _ l]; exact mem_toList.1 (List.getElem_mem l)
    · rw [List.getD_eq_getElem _ _ p, List.getD_eq_getElem _ _ (q.trans p)]; exact mt (nodup_toList _).getElem_inj_iff.1 q.ne
    obtain ⟨i, l, e⟩ := List.getElem_of_mem (mem_toList.2 m)
    exact ⟨i, l, (List.getD_eq_getElem _ _ l).trans e⟩
  obtain ⟨F, iff⟩ : ∃ F : ℕ → Submodule A.R (ι → A.N), ∀ i v, v ∈ F i ↔ ∀ l < i, v (e l) = 0 := ⟨fun i => ⨅ l < i, (LinearMap.proj (e l)).ker, by simp⟩
  have alone {U : A.Sub} {v} (p : v ∈ along J U) (q : v ∈ F k) : v = Pi.single o (v o) := funext fun t => by
    obtain rfl | n := eq_or_ne t o; · simp
    rw [Pi.single_eq_of_ne n]
    exact if m : t ∈ J then let ⟨i, l, e⟩ := onto t (mem_erase.2 ⟨n, m⟩); e ▸ (iff ..).1 q i l else (mem_along.1 p).2 t m
  have zero {U V : A.Sub} (l : U ≤ V) : 𝔤 U V ≤ η := (QuaternionForms.Gauge.eq_zero _ l).trans_le (by simp)
  convert (plain.acts ((power ι A).action h)).has_sum (b := b) (m := k + 1) (K := F) (π := fun _ => (A.action h).hom) (ψ := fun i => LinearMap.proj (φ := fun _ => A.N) (e i))
    (ε := fun _ => η + η) (u := fun i => if i < k then x else y) (η := j * (η + η)) (r.lattice top bot).keeps
    ⟨by ext; simp [iff], fun i => by ext; simp [iff, Nat.forall_lt_succ_right, -Order.lt_add_one_iff], fun _ _ _ => hom_power ..⟩ (fun n _ => ?_) (fun i l => ?_) ?_ using 1
  · rw [sum_range_succ, sum_congr rfl fun i m => ite_eq_left (mem_range.1 m), ← card]; simp
  · refine (QuaternionForms.Gauge.eq_zero _ fun w m => ?_).trans_le (by simp)
    have z := (iff ..).1 m.2
    rw [alone m.1.1 ((iff ..).2 fun l p => z l (by omega)), ← last, z k (by omega)]; simp
  · split
    · rename_i lt
      obtain ⟨ne, i'⟩ := mem_erase.1 (inside i lt)
      refine u.near fun n p => ⟨le_trans ?_ (le_self_add.trans (lasts n p)), zero (Submodule.map_le_iff_le_comap.2 fun w m => (mem_along.1 m.1.1).1 _)⟩
      refine le_trans ?_ (QuaternionForms.Gauge.mono_left _ (Submodule.map_le_iff_le_comap.2 (r.maps (e i) _)))
      rw [QuaternionForms.Gauge.map_left _ (φ _), ← QuaternionForms.Gauge.self_inf _ _ (.comap (φ _) _)]
      refine QuaternionForms.Gauge.anti_right _ fun w m => ?_
      obtain ⟨s, p, t, q, eq⟩ := Submodule.mem_sup.1 m.2
      exact ⟨Pi.single (e i) w - Pi.single o s, ⟨⟨sub_mem (single_mem i' m.1) (single_mem mem p), by simpa [one, ← eq] using! q⟩,
        (iff ..).2 fun l p => by simp [inj i lt l p, (mem_erase.1 (inside l (p.trans lt))).1]⟩, by simp [ne]⟩
    obtain rfl : i = k := by omega
    refine v.near fun n p => ⟨zero fun w m => ?_, le_trans (QuaternionForms.Gauge.mono_left _ (Submodule.map_le_iff_le_comap.2 fun w m => ?_)) (le_add_self.trans (lasts n p))⟩
    · exact ⟨Pi.single o w, ⟨⟨single_mem mem (le _ m), by simpa [one] using bot.mono (c := _ + G) (le_add_of_nonneg_right r.nonneg) m⟩,
        (iff ..).2 fun l p => by simp [(mem_erase.1 (inside l p)).1]⟩, by simp [last]⟩
    have z := Submodule.mem_comap.1 m.1.2
    rw [alone m.1.1 m.2] at z
    exact ⟨(mem_along.1 m.1.1).1 _, by simpa [one, last] using! z⟩
  rw [sum_const, card_range, nsmul_eq_mul, card]; gcongr

def _root_.FormsAsCovers.Summit.Far.Double.cost (d K j : ℕ) [NeZero d] : ℝ≥0 :=
  2 ^ (d + 1) * (3 * d + 5) * (next d K * (j * (2 * more d (next d K)))) + next d K * (j * 2) + (j + 3)

omit top bot in
set_option maxHeartbeats 1000000 in
theorem tame (u : A.Tame T N δ m η Γ x) (v : A.Tame T N δ m η Z y) (up : 0 ≤ h.1) (narrow : δ ∈ Set.Icc 0 1) (few : #J ≤ j) (far : more d (next d K) ≤ N)
    (lasts : ∀ t ∈ Set.Icc 0 (N + 3 * d : ℝ), Lasts Γ Z G (t • 𝐡) η) : (power ι A).Tame T K δ (j * m) (cost d K j * η) (joint J φ G Γ Z) ((#J - 1) * x + y) := by
  have top := u.toLattice; have bot := v.toLattice
  have long : next d K < N := lt_more.trans_le far
  have short : K < N := by have := le_next (r := d) (b := K); simp only [wider] at this; omega
  have lat := r.lattice top bot
  obtain ⟨⟨_, p⟩, _, q⟩ := And.intro ((plain.acts (A.action h)).exists_has top.keeps (u.fair.mono far le_rfl)) ((plain.acts (A.action h)).exists_has bot.keeps (v.fair.mono far le_rfl))
  have row {n} (l : n ≤ next d K) {t : ℝ} (z : 0 ≤ t) (k : t ≤ 3 * d) : Lasts Γ Z G (n • 𝐡 + t • 𝐡) η := by
    simpa only [add_smul, Nat.cast_smul_eq_nsmul] using lasts (n + t) ⟨by positivity, add_le_add (mod_cast l.trans long.le) k⟩
  have one : (1 : ℝ≥0) ≤ more d (next d K) := Nat.one_le_cast.2 (Nat.zero_lt_of_lt lt_more)
  have fair := (r.has top bot plain le p q few fun n l => (show equationDefect Γ Z G (n • 𝐡) ≤ η by simpa using row l le_rfl (by positivity)).trans
    (ENNReal.coe_le_coe.2 (le_mul_of_one_le_left' one))).isNearlyRegularLattice_of_has lat.keeps
  refine ⟨lat, fair.mono le_rfl ?_, ?_, fun n o => ?_, ?_⟩
  · rw [cost, add_mul _ _ η, add_mul _ _ η]; exact le_add_right (le_add_right (le_of_eq (by ring)))
  · refine Has.mono (η := next d K * (j * (η + η))) ?_ le_rfl (by rw [cost, add_mul _ _ η, add_mul _ _ η]; exact le_add_right (le_add_left (le_of_eq (by ring))))
    convert (r.twist _).has (top.twist _) (bot.twist _) plain (fun _ => le _) (u.has.mono long.le le_rfl) (v.has.mono long.le le_rfl) few fun n l => ?_ using 2
    · simp only [joint, add_right_comm _ G]
    simpa only [Lasts, equationDefect, add_right_comm _ G] using row l (by positivity) le_rfl
  · have n' := Icc_subset_Icc_right short.le o
    have l : (n : ℝ) + 1 ≤ N := mod_cast (mem_Icc.1 o).2.trans_lt short
    have first := lasts n ⟨by positivity, by linarith [d.cast_nonneg (α := ℝ)]⟩
    have second := lasts (n + δ) ⟨add_nonneg n.cast_nonneg narrow.1, by linarith [d.cast_nonneg (α := ℝ), narrow.2]⟩
    have p := u.margin n n'; have q := v.margin n n'
    have ord : ((n : ℝ) • 𝐡).1 ≤ ((n + δ) • 𝐡).1 := smul_le_smul_of_nonneg_right (le_add_of_nonneg_right narrow.1) up
    generalize (n : ℝ) • 𝐡 = a, (n + δ) • 𝐡 = c at *
    have step : 𝔤 (Γ (a + G) ⊓ Z (c + G)) (Z (a + G)) ≤ η + (η + η) := by
      refine (QuaternionForms.Gauge.triangle _ _ ((Γ a ⊔ Z (a + G)) ⊓ Z (c + G)) _).trans (add_le_add ((QuaternionForms.Gauge.inf_inf ..).trans (by simpa using le_self_add.trans first)) ?_)
      rw [sup_comm, sup_inf_assoc_of_le _ (bot.mono (a := a + G) (c := c + G) (add_le_add ord le_rfl)), QuaternionForms.Gauge.self_sup]
      exact (QuaternionForms.Gauge.mono _ (inf_le_inf_right _ (top.mono ord)) (bot.mono (a := a) (c := a + G) (le_add_of_nonneg_right r.nonneg))).trans
        ((QuaternionForms.Gauge.triangle ..).trans (add_le_add (le_add_self.trans second) q))
    refine (QuaternionForms.Gauge.triangle _ _ (along J (Γ a) ⊓ (Z (c + G)).comap (total φ)) _).trans ((add_le_add (QuaternionForms.Gauge.inf_inf ..) ((r.gauge_le ..).trans step)).trans ?_)
    grw [QuaternionForms.Gauge.self, gauge_along, p, few]
    exact le_trans (le_of_eq (by push_cast; ring)) (ENNReal.coe_le_coe.2 (mul_le_mul_left le_add_self η))
  refine (QuaternionForms.Gauge.mono _ inf_le_left (along_bot (J := J)).le).trans ?_
  grw [gauge_along, (u.shorten up short.le).bounded, few]; simp

omit top bot le in
theorem quotient {g : κ → Deg h} (q : A.Quotient T g N δ m η ζ Γ Z x) (up : 0 ≤ h.1) (narrow : δ ∈ Set.Icc 0 1) (few : #J ≤ j) (far : more d (next d K) ≤ N)
    (lasts : ∀ t ∈ Set.Icc 0 (N + 3 * d : ℝ), Lasts Γ Z G (t • 𝐡) η) :
    (power ι A).Quotient T g K δ (j * m) (cost d K j * η) (η + ζ) (along J <| Γ ·) (joint J φ G Γ Z) x := by
  obtain ⟨a, u, v⟩ := q.tame
  have short : K ≤ N := by have := le_next (r := d) (b := K); have := (lt_more (r := d)).trans_le far; simp only [wider] at *; omega
  refine ⟨⟨_, ?_, r.tame plain q.le u v up narrow few far lasts⟩, fun _ => inf_le_left, fun i D => le_inf (along_mono ((q.kills i D).trans (q.le D)))
    ((r.total_le _).trans (Submodule.comap_mono (sub_add_eq_add_sub D (g i) G ▸ q.kills i _))), fun n o => ?_⟩
  · convert r.tame plain le_rfl u u up narrow few far fun t _ => by simp [Lasts, equationDefect, QuaternionForms.Gauge.eq_zero] using 1
    exacts [r.joint_self.symm, by ring]
  have n' := Icc_subset_Icc_right short o
  have k := r.gauge_le (Z := Z) ⊤ ((n : ℝ) • 𝐡)
  simp only [Submodule.comap_top, inf_top_eq] at k
  have first := le_self_add.trans (lasts n ⟨by positivity, le_add_of_le_of_nonneg (mod_cast (mem_Icc.1 n').2) (by positivity)⟩)
  rw [ENNReal.coe_add]
  refine k.trans ((QuaternionForms.Gauge.triangle ..).trans (add_le_add first ?_))
  exact (QuaternionForms.Gauge.sup_self ..).trans_le ((QuaternionForms.Gauge.anti_right _ (v.mono (le_add_of_nonneg_right r.nonneg))).trans (q.size n n'))

end Repeats

theorem isFree_along {Γ ρ} (f : Boxes.IsFree A Γ ρ) (some : J.Nonempty) : Boxes.IsFree (power ι A) (along J <| Γ ·) (#J * ρ) where
  pos := mul_pos (mod_cast some.card_pos) f.pos
  maps m _ k := mem_along.2 ((mem_along.1 k).imp (fun p i => f.maps m (p i)) fun p i n => by simp [p i n])
  size {a} c := by simpa [f.size c, mul_assoc, ENNReal.ofReal_mul] using gauge_along J (Γ a) ⊥
  spans {a D} p q := (f.spans p q).imp fun x k => ⟨k.1, fun v m => by
    obtain ⟨m, z⟩ := mem_along.1 m
    rw [← univ_sum_single v]
    refine sum_mem fun i _ => if n : i ∈ J then ?_ else by simp [z i n]
    refine (Finset.sup_le (a := Submodule.comap (LinearMap.single A.R (fun _ => A.N) i) _) fun l _ => ?_) (k.2 (m i))
    rintro _ ⟨w, m, rfl⟩
    exact le_sup (f := fun l => (along J (Γ (a + d • D))).map ((power ι A).y (X.self.fn (x l)))) (mem_univ l)
      ⟨_, single_mem n m, funext fun t => by simp [Pi.single_apply, apply_ite (A.y _)]⟩⟩
  inf p q r l _ m := mem_along.2 ((mem_along.1 m.1).imp_left fun k i => f.inf p q r l ⟨k i, (mem_along.1 m.2).1 i⟩)

end FormsAsCovers.Summit.Far.Double
