import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CrossRatioCovering

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {r : ℕ} {P : Type} [Group P] [TopologicalSpace P] {S : CuspidalExtension.ProPSurfaceGroup p 0 r P} {O : Subgroup P} {a b : Cusp₂ S} (κ : CuspidalAut S)
theorem ps_character_map_pow {e : Cusp₂ S → ℤ_[p]} {ψ : P → ℤ_[p]} (h : IsCuspCharacter O e ψ) {y} (m : y ∈ O) (n : ℕ) : ψ (y ^ n) = n * ψ y := by
  induction n with
  | zero => simpa using h.one
  | succ n i => rw [pow_succ, h.2.1 _ (pow_mem m n) _ m, i]; push_cast; ring
theorem ps_eq_prime_pow_mul_ps_sb (n) (k : LayerProperties S O) (k' : LayerProperties S (sb O a b n)) (t : ¬ SameCuspClass O a b) : ∀ y ∈ sb O a b n, ps O a b y = p ^ n * ps (sb O a b n) a b y :=
  k'.un _ _ (fun y => p ^ n * ps (sb O a b n) a b y) ((k.ps a b).res (coveringSubgroup_le n))
    ⟨continuousOn_const.mul (k'.ps a b).1, fun x m y l => by simp only [(k'.ps a b).2.1 x m y l, mul_add], fun c => by
      show p ^ n * ps (sb O a b n) a b _ = ps O a b _
      rw [(k'.ps a b).2.2]
      by_cases s : ThreeDistinctCuspClasses O a b c
      · rw [(k.ram a b n t c).1 s, (k.ps a b).2.2, s.dv, (s.mono (coveringSubgroup_le n)).dv, mul_zero]
      · have u : SameCuspClass (sb O a b n) c a ↔ SameCuspClass O c a := ⟨.mono (coveringSubgroup_le n), k.fst t n⟩
        have v : SameCuspClass (sb O a b n) c b ↔ SameCuspClass O c b := ⟨.mono (coveringSubgroup_le n), k.snd t n⟩
        rw [((k.ram a b n t c).2 s).1, ps_character_map_pow (k.ps a b) (k.gm c), (k.ps a b).2.2]
        simp only [dv, u, v, Nat.cast_pow]⟩
theorem apply_mem_mp_iff (y : P) : κ.1.1 y ∈ CuspidalAut.mp κ O ↔ y ∈ O := Subgroup.mem_map_iff_mem (f := κ.1.1.toMonoidHom) κ.1.1.injective
theorem cl_mp_iff (a b : Cusp₂ S) : SameCuspClass (CuspidalAut.mp κ O) (κ.1.2.2 a) (κ.1.2.2 b) ↔ SameCuspClass O a b :=
  ⟨fun ⟨z, m, e⟩ => by
    obtain ⟨y, rfl⟩ := κ.1.1.surjective z
    exact ⟨y, (apply_mem_mp_iff κ y).1 m, κ.1.2.2.injective (e.trans (CuspidalAut.smul κ y b).symm)⟩,
   fun ⟨y, m, e⟩ => ⟨κ.1.1 y, (apply_mem_mp_iff κ y).2 m, by rw [e, CuspidalAut.smul]⟩⟩
theorem ps_mp_apply₂ (k : LayerProperties S O) (k' : LayerProperties S (CuspidalAut.mp κ O)) (a b : Cusp₂ S) : ∀ y ∈ O, ps (CuspidalAut.mp κ O) (κ.1.2.2 a) (κ.1.2.2 b) (κ.1.1 y) = κ.1.2.1 * ps O a b y := by
  have h := k'.ps (κ.1.2.2 a) (κ.1.2.2 b)
  have g := k.ps a b
  refine k.un (fun c => κ.1.2.1 * dv O a b c) (fun y => ps (CuspidalAut.mp κ O) (κ.1.2.2 a) (κ.1.2.2 b) (κ.1.1 y)) (fun y => κ.1.2.1 * ps O a b y)
    ⟨h.1.comp κ.2.1.continuousOn fun y m => (apply_mem_mp_iff κ y).2 m, fun x m y l => by
      simp only [map_mul, h.2.1 _ ((apply_mem_mp_iff κ x).2 m) _ ((apply_mem_mp_iff κ y).2 l)], fun c => ?_⟩
    ⟨continuousOn_const.mul g.1, fun x m y l => by simp only [g.2.1 x m y l, mul_add], fun c => by simp only [g.2.2]⟩
  obtain ⟨i, e, u, -⟩ := k.cusp c
  obtain ⟨j, -, u', v⟩ := k'.cusp (κ.1.2.2 c)
  have w : ∀ t : ℤ_[p], (p : ℤ_[p]) ^ j ∣ t ↔ (p : ℤ_[p]) ^ i ∣ t := fun t => by
    rw [← u, ← apply_mem_mp_iff κ, κ.2.2.2, u', Units.dvd_mul_left]
  have x := PadicInt.prime_p (p := p)
  obtain rfl : i = j := le_antisymm ((pow_dvd_pow_iff x.ne_zero x.not_isUnit).1 ((w _).1 dvd_rfl)) ((pow_dvd_pow_iff x.ne_zero x.not_isUnit).1 ((w _).2 dvd_rfl))
  show ps _ _ _ (κ.1.1 (gn O c)) = _ * _
  rw [e, κ.2.2.2, mul_comm, v _ _ _ h]
  simp only [dv, cl_mp_iff]
theorem mp_sb (k : LayerProperties S O) (k' : LayerProperties S (CuspidalAut.mp κ O)) (a b : Cusp₂ S) (n) : CuspidalAut.mp κ (sb O a b n) = sb (CuspidalAut.mp κ O) (κ.1.2.2 a) (κ.1.2.2 b) n := by
  ext z
  obtain ⟨y, rfl⟩ := κ.1.1.surjective z
  rw [apply_mem_mp_iff, k.mem, k'.mem, apply_mem_mp_iff]
  exact and_congr_right fun m => by rw [ps_mp_apply₂ κ k k' a b y m, Units.dvd_mul_left]
theorem layersGenusZero_of_layer_lemmas (l0 : L0) (l1 : L1) (l2 : L2) : LayersGenusZero := fun p _ n P _ _ _ S => by
  have g : ∀ O, IsLayer₂ S O → IsGenusZeroSubgroup S O := fun O l => by
    induction l with
    | top => exact l0 p n P S
    | step m _ t i => exact l2 p n P S _ _ _ m i t
  have k : ∀ O, IsLayer₂ S O → LayerProperties S O := fun O l => l1 p n P S O (g O l)
  have y : ∀ (κ : CuspidalAut S) O, IsLayer₂ S O → IsLayer₂ S (CuspidalAut.mp κ O) := fun κ O l => by
    induction l with
    | top => rw [CuspidalAut.mp_top]; exact .top
    | step m l t i => rw [mp_sb κ (k _ l) (k _ i)]; exact i.step m (mt (cl_mp_iff κ _ _).1 t)
  exact fun O l => ⟨g O l, k O l, fun a b m t => ps_eq_prime_pow_mul_ps_sb m (k O l) (k _ (l.step m t)) t, fun κ => ⟨y κ O l, fun a b =>
    ⟨cl_mp_iff κ a b, ps_mp_apply₂ κ (k O l) (k _ (y κ O l)) a b, mp_sb κ (k O l) (k _ (y κ O l)) a b⟩⟩⟩
end ProPGrothendieck.AbsoluteGenusZero
