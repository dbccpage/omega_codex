import Gln.GaussianModel.FiniteCovers.Entropy.LeadingDigits.NearestFlag
import Gln.GaussianModel.FiniteCovers.Entropy.FlagCalculus.Bounds

noncomputable section
namespace FiniteCoverTheory.Entropy.Offset
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives Function Rules

variable {L : Lin} [World L] {C : Constants L} (G : Gauss C) {α β : Type*} {S T V : Finset Reg} {k : State → α} {k' : State → β} {γ : Gates}

theorem depends_pair (d : DependsOn k S) (d' : DependsOn k' T) : DependsOn (fun s => (k s, k' s)) ↑(S ∪ T) :=
  fun _ _ e => Prod.ext (d (by grind)) (d' (by grind))

theorem depends_map (d : DependsOn k S) (f : α → β) : DependsOn (fun s => f (k s)) S := fun _ _ e => congrArg f (d e)

def part (T : Finset Reg) (s : State) : States T := T.restrict s

theorem part_iff {s s'} : part T s = part T s' ↔ ∀ r ∈ T, s r = s' r := funext_iff.trans Subtype.forall
theorem depends_part (T) : DependsOn (part T) T := fun _ _ => part_iff.2

def reading (k : State → α) : L.SubspaceFlag := G.flag (.ker k)

theorem reading_congr_of_iff (e : ∀ s s', k s = k s' ↔ k' s = k' s') : reading G k = reading G k' := congrArg _ (Setoid.ext e)

theorem reading_eq_whole_flag (d : DependsOn k S) : reading G k = (whole G S).flag fun z => k (padded S z) :=
  congrArg (reading G) (funext fun s => (d fun _ => padded_restrict s).symm)

theorem within_whole (S) : (whole G S).Within S := ⟨depends_part S, fun _ => ⟨by simp +contextual [whole_set], by simp +contextual [whole_set]⟩⟩

theorem reading_in_on_sitesOf (d : DependsOn k S) : (reading G k).In (On (G.sitesOf S) ·) := reading_eq_whole_flag G d ▸ Model.sited_flag _ (within_whole G S).get _
theorem mean_reading_eq_zero (d : DependsOn k S) : (reading G k).mean = 0 := by simp [reading_eq_whole_flag G d]
theorem apart (D : Disjoint S T) : Disjoint (G.sitesOf S) (G.sitesOf T) := G.disjoint_sitesOf (mod_cast D)
theorem sites_union : G.sitesOf ↑(S ∪ T) = G.sitesOf S ∪ G.sitesOf T := by simp [Gauss.sitesOf, Set.image_union]
theorem countable (T) : (G.sitesOf T).Countable := (Set.to_countable _).image _

theorem reading_in_off_of_disjoint (d : DependsOn k S) (D : Disjoint S T) : (reading G k).In (Off C (G.sitesOf T)) :=
  fun t => ⟨reading_eq_whole_flag G d ▸ Model.const_flag _ _ t, On.compl (reading_in_on_sitesOf G d t) (apart G D.symm)⟩

theorem gate_inv_smul_reading (d : DependsOn k S) (γ) : G.gate γ⁻¹ • reading G k = reading G fun s => k (γ.1 s) := by
  rw [reading_eq_whole_flag G d, Model.smul_flag_eq]; exact congrArg (reading G) (funext fun s => d fun _ => padded_restrict _)

theorem reading_add_eq_reading_prod (d : DependsOn k S) (d' : DependsOn k' T) (D : Disjoint S T) : reading G k + reading G k' = reading G fun s => (k s, k' s) := by
  obtain ⟨P, a, b⟩ := (within_whole G S).exists_prod (within_whole G T) D
  rw [reading_eq_whole_flag G d, reading_eq_whole_flag G d', ← a, ← b]
  refine (P.flag_add_of_info (info_fst_snd (k ∘ padded S) (k' ∘ padded T))).trans (congrArg (reading G) (funext fun s => ?_))
  rw [show P.lens.get s = (S.restrict s, T.restrict s) from Prod.ext congr(($a).lens.get s) congr(($b).lens.get s)]
  exact Prod.ext (d fun _ => padded_restrict s) (d' fun _ => padded_restrict s)

theorem gate_inv_smul_eq_of_disjoint {y : L.SubspaceFlag} (g : ActsOn S γ.1) (o : y.In (On (G.sitesOf T) ·)) (D : Disjoint S T) : G.gate γ⁻¹ • y = y :=
  Aut.smul_flag_eq_self (G.on_gate (γ := γ⁻¹) g.symm) fun t => On.compl (o t) (apart G D)

def seen (T : Finset Reg) (k : State → α) : L.SubspaceFlag := reading G fun s => (k s, part T s)

def proj (T : Finset Reg) (k : State → α) : L.SubspaceFlag := (exists_nearest C (reading_in_on_sitesOf G (depends_part T)) (seen G T k)).choose

theorem nearest (T : Finset Reg) (k : State → α) : Nearest C (G.sitesOf T) (reading G (part T)) (seen G T k) (proj G T k) := Exists.choose_spec _

theorem gate_inv_smul_seen (d : DependsOn k V) (e : ∀ s s', part T (γ.1 s) = part T (γ.1 s') ↔ part T s = part T s') :
    G.gate γ⁻¹ • seen G T k = seen G T fun s => k (γ.1 s) := (gate_inv_smul_reading G (depends_pair d (depends_part T)) γ).trans (reading_congr_of_iff G (by simp [e]))

theorem part_fix (g : ActsOn S γ.1) (D : Disjoint S T) (s) : part T (γ.1 s) = part T s := part_iff.2 fun r m => g.writes s r (Finset.disjoint_right.1 D m)

theorem gate_inv_smul_proj (d : DependsOn k V) (g : ActsOn S γ.1) (D : Disjoint S T) : G.gate γ⁻¹ • proj G T k = proj G T fun s => k (γ.1 s) := by
  have o {γ : Gates} (g : ActsOn S γ.1) : Off C (G.sitesOf T) (Aut.graph (G.gate γ)) := ⟨G.const_gate γ, On.compl (G.on_gate g) (apart G D.symm)⟩
  refine ((nearest G T k).aut (o (γ := γ⁻¹) g.symm) (by simpa using o g)).unique ?_
  rw [gate_inv_smul_seen G d (by simp [part_fix g D])]; apply nearest

theorem proj_comp_gate_eq (d : DependsOn k V) (g : ActsOn T γ.1) : (proj G T fun s => k (γ.1 s)) = proj G T k := by
  have e {w : L.SubspaceFlag} (m : w.In (Off C (G.sitesOf T))) :
      d2 (seen G T fun s => k (γ.1 s)) (w + reading G (part T)) = d2 (seen G T k) (w + reading G (part T)) := by
    have i s s' : part T (γ.1 s) = part T (γ.1 s') ↔ part T s = part T s' := by
      simp only [part_iff]; exact ⟨fun e => by simpa using g.symm.reads e, g.reads⟩
    rw [← d2_aut (G.gate γ⁻¹) (seen G T k), gate_inv_smul_seen G d i, aut_add, gate_inv_smul_reading G (depends_part T), reading_congr_of_iff G i,
      Aut.smul_flag_eq_self (y := w) (G.on_gate (γ := γ⁻¹) g.symm) fun t => (m t).2]
  have a := nearest G T k; have b := nearest G T fun s => k (γ.1 s)
  exact b.eq a.off (le_antisymm (by simpa only [e a.off, e b.off] using a.le b.off) (b.le a.off))

variable (d : DependsOn k ↑(S ∪ T))
include d

theorem depends_seen : DependsOn (fun s => (k s, part T s)) ↑(S ∪ T) := (depends_pair d (depends_part T)).mono (by simp)

theorem on_proj : (proj G T k).In (On (G.sitesOf S) ·) := fun t =>
  On.mono (On.inter ((nearest G T k).sites (reading_in_on_sitesOf G (depends_seen d)) (sites_union G ▸ Set.subset_union_right) (countable G _) t)
    ((nearest G T k).off t).2) (by rw [sites_union]; exact fun _ h => h.1.resolve_right h.2)

theorem proj_union_of_disjoint (D : Disjoint (S ∪ T) V) : proj G (T ∪ V) k = proj G T k := by
  have n := (nearest G T k).nearest_add_of_disjoint (reading_in_on_sitesOf G (depends_seen d)) (sites_union G ▸ Set.subset_union_right) (countable G _)
    (reading_in_on_sitesOf G (depends_part V)) (apart G D)
  rw [seen, reading_add_eq_reading_prod G (depends_seen d) (depends_part V) D, reading_add_eq_reading_prod G (depends_part T) (depends_part V) (D.mono_left (by simp)), ← sites_union,
    reading_congr_of_iff G (k' := part (T ∪ V)) (by simp only [Prod.mk.injEq, part_iff]; grind),
    reading_congr_of_iff G (k := fun s => (_, part V s)) (k' := fun s => (k s, part (T ∪ V) s)) (by simp only [Prod.mk.injEq, part_iff]; grind)] at n
  exact (nearest ..).unique n

theorem proj_pair (d' : DependsOn k' V) (D : Disjoint (S ∪ T) V) : (proj G T fun s => (k s, k' s)) = proj G T k + reading G k' := by
  refine (((nearest G T k).add (reading_in_on_sitesOf G (depends_seen d)) (sites_union G ▸ Set.subset_union_right) (countable G _) (reading_in_off_of_disjoint G d' D.symm)
    (mean_reading_eq_zero G d')).unique ?_).symm
  rw [show seen G T k + reading G k' = seen G T fun s => (k s, k' s) from
    (reading_add_eq_reading_prod G (depends_seen d) d' D).trans (reading_congr_of_iff G (by simp [and_right_comm]))]
  apply nearest

end FiniteCoverTheory.Entropy.Offset
