# Case M — a rescue decision, a delayed camera record, and a common future

A and B share a cabin on S1. A sees a cue change, B checks it, and they have 92.12 seconds on their cabin clock to decide what to do. They can agree on the color and still disagree about authorizing a rescue command for someone they know. Bob has his own input and about 96.04 seconds on S3. Their two committed commands reach the rescue controller on S1 in time for one joint operation. C, at a lower radius on S2, records this encounter about fifteen days later. The camera’s closing deadline makes a measurable difference to which footage C can accept.

## Geometry and living conditions

Choose the vacuum exterior of a quiet, isolated, nonrotating spherical source G. The three station centres share one radial line. During the events on each station its engines hold it at fixed radius and angles. Use Schwarzschild time \(t\), measured in seconds at infinity, \(u=r/c\) in light-travel seconds of **areal coordinate**, \(K=r_s/c=100{,}000\) s, \(f(u)=1-K/u\), and \(N=\sqrt f\). All three stations are outside the horizon. The metric and ordinary causal propagation in this exterior are physical terms. The formulas below follow from those terms. [G01, §§2, 4](g01_output.md) · [Tong, General Relativity, §6.1](https://www.damtp.cam.ac.uk/user/tong/gr/grhtml/S6.html)

| Station | \(u\) | Centre lapse \(d\tau/dt\) | Proper acceleration while holding station |
|---|---:|---:|---:|
| C, S2 | \(625K/49\) | \(24/25\) | 9.60 m/s² |
| A and B, S1 | \(2500K/99\) | \(49/50\) | 2.40 m/s² |
| Bob, S3 | \(u_1+300\) | \(N_3=\sqrt{1-K/(u_1+300)}\simeq0.98000240\) | 2.40 m/s² |

The acceleration is \(cK/(2u^2N)\). Even at C, the radial free-fall tidal acceleration difference across 2 m is about \(2K/u_C^3=9.6\times10^{-14}\) m/s² (the factor 2 here is the body length in metres). The people can sit, speak, and operate controls at these accelerations. Use prepositioned, pressurized cabins with life support, station keeping and adequate shielding in the stipulated quiet environment. S1 needs to hold through the rescue gate, S3 through transmitting its packet, and S2 during the predicted reception. No crew needs to hover for the entire light flight. The benchmark assumes earlier clock transfer, pointing, sufficient photon flux, pre-distributed pairs and faithful local quantum storage and readout. No deployment, human trial, link budget or achieved error bound is reported.

## The scheduled events

Use \(\tau_1=(49/50)t\), \(\tau_3=N_3t\) as local clock labels during each dwell. Set C’s clock label to zero at the first received opening mark, so \(\tau_C=(24/25)(t-D)\) during reception. \(D\) is the inward propagation delay derived below. These independently set origins allow the parties to compute events on their own clocks. Include both participants and all input generators, sensors, cables and latches on their respective wing. Timing guards allow one coordinate second either side of nominal input and latch times. A and B sit a few metres apart at essentially the same radius. The quoted human durations are nominal station-clock durations for seated participants.

| Actor and site | Coordinate \(t\), seconds | Local clock, seconds | Event |
|---|---:|---:|---|
| A/B, S1 optical head | 0 | 0 | Opening mark in the video of their shared cabin. |
| A/B, S1 | 2 to 60 | 1.96 to 58.80 | First access to fresh cue \(x\). A points it out, B checks what it means, they can correct a misreading. At 60 the local instrument measures the selected setting. |
| A/B, S1 | 60 to 96 | 58.80 to 94.08 | They see the result, discuss the separate rescue command and commit \(a\) at 96 under the stated policy. The physical latch closes even on refusal. |
| Bob, S3 | 4 to 65 | \(4N_3\) to \(65N_3\) | First access to fresh \(y\), interpretation, then local measurement at 65. |
| Bob, S3 | 65 to 102 | \(65N_3\) to \(102N_3\) | Bob considers the consequence, then commits \(b\) or registers refusal at 102. |
| A/B, S1 optical head | 100 | 98 | Closing mark seals the frames showing the cue, discussion and commitment. |
| A/B and Bob, wing endpoints | [1,97] and [3,103] | [0.98,95.06] and \([3N_3,103N_3]\) | Outward timing guards from first physical access to final physical latch. Each station dispatches its sealed settings/actions or failure packet from its centre terminal within one more coordinate second. |
| Rescue controller, S1 | 430 | 421.40 | Both packets can be present. The controller applies the protocol’s compatibility rule and selects the stipulated rescue response here. |
| C, S2 recorder | \(D\) to \(D+100\) | 0 to 96 | C receives the opening and closing marks on two radial light rays. C’s footage gate closes at 97 local seconds, \(t=D+97/(24/25)\). |

From fresh input to action the nominal intervals are \((96-2)49/50=92.12\) s and \((102-4)N_3\simeq96.04\) s. These include actual time for attending, checking, measuring and committing. The scored policy requires faithful use of the settings and outcomes. Refusal, override, late action and misreading remain possible events whose scoring must be specified. Equal cue judgments, identical action bits, and agreement in how it felt are three different claims.

## What C receives

In the chosen units the metric gives \(ds^2/c^2=-f\,dt^2+du^2/f+u^2d\Omega^2\). At constant position \(d\tau=Ndt\). A direct radial light ray between \(u<v\) takes coordinate time

\[
T(u,v)=\int_u^v\frac{dw}{1-K/w}=v-u+K\log\frac{v-K}{u-K}.
\]

Thus \(D=T(u_C,u_1)\simeq1{,}322{,}165.66\) s (15.30 days). A frame received at \(t\) was emitted at \(t-D\). Repeating this map for two successive wave crests gives \(\nu_C/\nu_1=N_1/N_C=49/48\), a blueshift. Use a staffed recorder on S2 and an optical head on S1 viewing the cabin, encoding frames and transmitting a directed stream with the source timestamps and calibrated color-channel labels. The receiver accepts the shifted carrier band and decodes the frames. For a source pilot of wavelength 630 nm the corresponding received wavelength is \(630(48/49)\simeq617.14\) nm. Recover the source wavelength by multiplying the received wavelength by \(49/48\). The chosen optical carrier and the crew’s felt color have separate roles. T01 distinguishes the sourced event, the delivered recording and C’s later reading. [T01 adapter](../lean4/t01_verified.lean)

**Camera deadline.** To retain a sealed rescue record C needs both marks within 97 local seconds of the opening mark. The source sequence occupies 98 source seconds. The stationary GR prediction is \(98(48/49)=96\) receiver seconds and the sealed recording qualifies. Compare the equal-rate timing approximation which copies the source elapsed seconds to the receiver while keeping the first arrival, source sequence, final mark and receiver gate fixed. It predicts 98 receiver seconds and rejects the same record as late. A total uncertainty of at most 0.25 C seconds on the measured elapsed time relative to the gate preserves both decisions, with at least 0.75 s to spare on either side. This is a named calibration comparison. A separate experiment would be needed to distinguish curvature from every accelerated flat-space construction.

## Why a direct signal or a relay arrives too late

Let \(U=u+K\log((u-K)/K)\) be the optical radial coordinate in seconds. For every future causal path the metric gives \(dt\ge |du|/f=|dU|\). Integrating over every leg, including waiting and changes in direction, gives \(\Delta t\ge\sum|\Delta U_i|\ge|U_{\rm end}-U_{\rm start}|\). The direct radial null ray attains the centre-to-centre distance. A relay via C adds twice \(D\) to a centre-to-centre direct trip if it forwards immediately. Angular detours, moving relays and ordinary processing also obey the bound. [T09’s full-window method](t09_curved_spacetime_causal_envelope_output.md)

For the two wing centres \(1<1/f(w)\le 2500/2401\) on the connecting segment, so \(300<T(u_1,u_3)\le300(2500/2401)<313\) s. The exact integral gives 312.3691 s. Bound each cabin endpoint, including any accessible upstream line, within 0.5 s in \(U\) of its station centre. This deliberately loose spatial allowance puts **every** cross-wing flight above 299 s. In one coordinate time system the earliest arrival minus the latest opposing commitment is therefore

| Current information | Earliest arrival bound | Latest opposing latch | Margin |
|---|---:|---:|---:|
| S1 cue to Bob | \(>1+299=300\) | 103 | **\(>197\) s** |
| Bob’s input to S1 | \(>3+299=302\) | 97 | **\(>205\) s** |

The input generators must have no earlier accessible precursor carrying the trial bit. Independence from the shared preparation and the other wing’s input is a further protocol term. **Negative control:** expose Bob’s very same current bit upstream and transmit it from the S3 centre by \(t=-259\). Its direct ray reaches S1 before \(t=54\), before the crew measures at 60 or commits at 96. Waiting at the receiver gives a causal path into the commitment. The nominal timestamp in Bob’s log could still read 4.

Conversely, a faithful dispatch from S3 by \(103+1\) arrives at the S1 centre before \(104+313=417\). S1’s own packet is there by 98. The fixed gate at 430 lies in both commitments’ causal future. The controller can act on the settings and commands there. C’s footage records an earlier event and travels separately.

## Which result was checked

Sources inspected at Omega commit **f002afe8920a7a2fa151f5411a3f1e33bd8b5855** include G01’s stationary optical transfer, T09’s detector-window comparison, repaired T03’s positive forward histories and DER-384’s event matches. T03’s duration proof uses its stated flat rates. DER-384 supplies the change-of-origin bookkeeping for declared matches. The Schwarzschild lapse and integral above provide the additional calibration for this one stationary dwell. Travel legs, a physical return itinerary and the general tally-to-proper-time obligation OWE-11003 remain open. OWE-11004 remains open for the people’s occurring experience. [Repaired T03](../lean4/t03_verified.lean) · [DER-384 clock comparison](../../../lean4/WitnessedDifference/ClockComparison.lean) · [DAG obligations](../../../dag/next_owed.md)

Run from the repository root:

~~~powershell
lean experiments/gerunds_reunion_astra/lean4/encounter_schedule.lean
~~~

Pinned Lean 4.33.0 checked five statements: the upper rectangle cross-product and 299 s cabin bound, both directed timing margins, the early direct transmission, the 430 s common-future gate, and the two error-tolerant camera decisions. All five printed empty axiom dependencies. The module checks exact integer arithmetic on the bounds derived on this page. The metric inequality and the optical integral have analytic derivations here. Engineering tolerances, live participation and the controller’s rescue consequences are benchmark terms. [Finite schedule check](../lean4/encounter_schedule.lean)

**Original comparisons.** G01’s case V retains forty Julian years (350,640 source hours) emitted over the retarded source interval and received in two C hours, \(R=175320\). Case H retains forty source hours received in two C hours, \(R=20\). Their offsets, receiver bandwidth and any reunion travel legs have to be supplied separately. Case M is the \(49/48\) recording and the human schedule above. [G01’s authoritative case table](g01_output.md)
