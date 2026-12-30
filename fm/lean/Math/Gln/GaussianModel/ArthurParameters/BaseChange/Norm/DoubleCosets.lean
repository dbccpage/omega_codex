import Gln.GaussianModel.ArthurParameters.BaseChange.Norm.ContractingCoset

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArthurParameters.Change.Norms
open NumberField Chevalley Filter Topology
open GaussianFoundations.Ideles (Place)
open DoubleCoset (doubleCoset mem_doubleCoset)
open scoped AdeleRing Pointwise Nat
variable {ι n E F : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {C : Cartan ι} (G : Chevalley C n) [Field E] [NumberField E] [Field F] [NumberField F]
  (v : Place E) {u : Place E} {w : Place F} {M : ℕ}

@[simp] theorem toReal_place (x) : toReal G E (G.place v x) = 1 := Subtype.ext (Arithmetic.arch_matrixAt _)
theorem component_place_ne (ne : u ≠ v) (x) : G.component u (G.place v x) = 1 := Subtype.ext (Arithmetic.ev_matrixAt_ne ne _)

theorem exists_replace (g r x) : ∃ k, toReal G E k = r ∧ G.component v k = x ∧ ∀ u ≠ v, G.component u k = G.component u g :=
  ⟨g * ofReal G E ((toReal G E g)⁻¹ * r) * G.place v ((G.component v g)⁻¹ * x), by simp +contextual [component_place_ne]⟩

variable {G} in
theorem ext_at {g h} (p : toReal G E g = toReal G E h) (q : G.component v g = G.component v h) (r : ∀ u ≠ v, G.component u g = G.component u h) : g = h :=
  ext_points p fun u => (eq_or_ne u v).elim (by rintro rfl; exact q) (r u)

theorem exists_away : ∃ f : G.points 𝔸[E] →* G.points 𝔸[E], ∀ g, toReal G E (f g) = 1 ∧ G.component v (f g) = 1 ∧ ∀ u ≠ v, G.component u (f g) = G.component u g := by
  choose f p q r using (exists_replace G v · 1 1)
  exact ⟨.mk' f fun _ _ => ext_at v (by simp [p]) (by simp [q]) fun u ne => by simp [r _ u ne], fun g => ⟨p g, q g, r g⟩⟩

@[irreducible] def away : G.points 𝔸[E] →* G.points 𝔸[E] := (exists_away G v).choose

def level (M : ℕ) : Subgroup (G.points 𝔸[E]) := (principal G E M).comap (away G v) ⊓ (radical G v).comap (G.component v)

@[simp] theorem toReal_away (g) : toReal G E (away G v g) = 1 := by unfold away; exact ((exists_away G v).choose_spec g).1
@[simp] theorem component_away (g) : G.component v (away G v g) = 1 := by unfold away; exact ((exists_away G v).choose_spec g).2.1
theorem component_away_ne (ne : u ≠ v) (g) : G.component u (away G v g) = G.component u g := by unfold away; exact ((exists_away G v).choose_spec g).2.2 u ne
@[simp] theorem away_away (g) : away G v (away G v g) = away G v g := ext_at v (by simp) (by simp) fun _ ne => component_away_ne G v ne _
@[simp] theorem away_ofReal (r) : away G v (ofReal G E r) = 1 := ext_at v (by simp) (by simp) (by simp +contextual [component_away_ne])
@[simp] theorem away_place (x) : away G v (G.place v x) = 1 := ext_at v (by simp) (by simp) (by simp +contextual [component_away_ne, component_place_ne])

theorem exists_mix (g r x) : ∃ k, toReal G E k = r ∧ G.component v k = x ∧ away G v k = away G v g :=
  let ⟨k, p, q, e⟩ := exists_replace G v g r x; ⟨k, p, q, ext_at v (by simp) (by simp) (by simpa +contextual [component_away_ne] using e)⟩

variable {G} in
theorem away_mem {g} (m : g ∈ principal G E M) : away G v g ∈ principal G E M := mem_principal.2 fun u => by
  obtain rfl | ne := eq_or_ne u v
  exacts [by simp, component_away_ne G v ne g ▸ mem_principal.1 m u]

theorem isLevel (ne : M ≠ 0) : IsLevel G v (level G v M) := by
  refine ⟨.inter (Subgroup.isOpen_mono (H₁ := principal G E M) (H₂ := (principal G E M).comap (away G v)) (fun _ => away_mem v) ?_)
    ((KatoIdentity.isOpen_radical G v).preimage (G.continuous_component v)), by simp [level], fun g m u => ?_, fun _ m => m.2, by simp [level]⟩
  · change IsOpen {g | g ∈ principal G E M}
    simp only [mem_principal', Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b => (GaussianFoundations.Ideles.isOpen_multiples ne).preimage ((continuous_entry a b).sub continuous_const)
  · obtain rfl | ne := eq_or_ne u v
    · exact (G.mem_integral_hyper u).2 (G.I_le_hyper _ (G.proUnipotentIwahori_le _ m.2))
    · exact (G.mem_integral_iff u).2 fun a b => GaussianFoundations.Ideles.mem_integers.2 (norm_le_of_cong (component_away_ne G v ne g ▸ mem_principal.1 m.1 u) a b)

variable {G}

theorem ext_away {g h} (p : toReal G E g = toReal G E h) (q : G.component v g = G.component v h) (r : away G v g = away G v h) : g = h :=
  ext_at v p q fun u ne => by rw [← component_away_ne G v ne, r, component_away_ne G v ne]

theorem exists_principal {V} (m : V ∈ 𝓝 1) : ∃ N ≠ 0, ∀ M, N ∣ M → ∀ g ∈ principal G E M, toReal G E g = 1 → g ∈ V := by
  by_contra! no
  choose M dvd g mem real out using fun k : ℕ => no k ! k.factorial_ne_zero
  have : Tendsto g atTop (𝓝 1) := G.isClosedEmbedding_points.tendsto_nhds_iff.2 <| tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun b =>
    tendsto_sub_nhds_zero_iff.1 <| GaussianFoundations.Ideles.hasBasis_small.tendsto_right_iff.2 fun N ne => (eventually_ge_atTop N).mono fun k le =>
      ⟨by
        have : GaussianFoundations.Ideles.arch ((g k).1 a b) = GaussianFoundations.Ideles.arch ((1 : G.points 𝔸[E]).1 a b) := congr($((real k).trans (toReal G E).map_one.symm).1 a b)
        classical simp [this],
        GaussianFoundations.Ideles.multiples_le ((Nat.dvd_factorial ne.bot_lt le).trans (dvd k)) (mem_principal'.1 (mem k) a b)⟩
  exact (this.eventually_mem m).exists.elim out

variable {v}

theorem mem_level {g} : g ∈ level G v M ↔ away G v g ∈ principal G E M ∧ G.component v g ∈ radical G v := .rfl

theorem away_map {f : E →+* F} (h : ∀ u, below f u = v ↔ u = w) (g) : away G w (G.mapPoints (adeleMap f) g) = G.mapPoints (adeleMap f) (away G v g) :=
  ext_at w (by simp [toReal_map]) (by simp [component_map G ((h w).2 rfl)]) fun u ne => by
    rw [component_away_ne G w ne, component_map G rfl, component_map G rfl, component_away_ne G v (mt (h u).1 ne)]

theorem mem_double {g a} : g ∈ doubleCoset (G.place v a) (level G v M) (level G v M) ↔
    away G v g ∈ principal G E M ∧ G.component v g ∈ doubleCoset a (radical G v) (radical G v) := by
  simp only [mem_doubleCoset, SetLike.mem_coe, mem_level]
  refine ⟨fun ⟨x, p, y, q, e⟩ => ⟨by simpa [e] using mul_mem p.1 q.1, _, p.2, _, q.2, by simp [e]⟩, fun ⟨m, x, p, y, q, e⟩ => ?_⟩
  exact ⟨G.place v x, by simpa, (G.place v x * G.place v a)⁻¹ * g, by simp [m, e, q, mul_assoc], (mul_inv_cancel_left ..).symm⟩

theorem relIndex_level (a) :
    (ConjAct.toConjAct (G.place v a) • level G v M).relIndex (level G v M) = (ConjAct.toConjAct a • radical G v).relIndex (radical G v) := by
  have : (level G v M).map (G.component v) = radical G v :=
    le_antisymm (Subgroup.map_le_iff_le_comap.2 inf_le_right) fun x m => ⟨G.place v x, by simpa [mem_level], by simp⟩
  refine .trans (congrArg Subgroup.index (Subgroup.ext fun g => ?_)) ((Subgroup.relIndex_comap ..).trans (congrArg _ this))
  simp [Subgroup.mem_subgroupOf, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ConjAct.smul_def, mem_level, (mem_level.1 g.2).1]

end ArthurParameters.Change.Norms
